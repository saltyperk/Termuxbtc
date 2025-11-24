#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <time.h>
#include <openssl/evp.h>
#include <openssl/bn.h>
#include <openssl/sha.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <signal.h>
#include <unistd.h>

// Global variables
volatile int found = 0;
volatile int stop_status = 0;
volatile unsigned long long total_keys = 0;
pthread_mutex_t lock;
char target_hash160[41];
BIGNUM *range_start;
BIGNUM *range_end;
BIGNUM *range_per_thread;
int num_threads;
time_t start_time;

// secp256k1 curve parameters
static BIGNUM *curve_p = NULL;
static BIGNUM *curve_a = NULL;
static BIGNUM *curve_b = NULL;
static BIGNUM *curve_n = NULL;
static BIGNUM *curve_Gx = NULL;
static BIGNUM *curve_Gy = NULL;

// Structure for threads
typedef struct {
    int thread_id;
    BIGNUM *start;
    BIGNUM *end;
} ThreadData;

// Initialize secp256k1 parameters
void init_curve_params(void) {
    curve_p = BN_new();
    curve_a = BN_new();
    curve_b = BN_new();
    curve_n = BN_new();
    curve_Gx = BN_new();
    curve_Gy = BN_new();
    
    BN_hex2bn(&curve_p, "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F");
    BN_hex2bn(&curve_a, "0");
    BN_hex2bn(&curve_b, "7");
    BN_hex2bn(&curve_n, "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141");
    BN_hex2bn(&curve_Gx, "79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798");
    BN_hex2bn(&curve_Gy, "483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8");
}

void free_curve_params(void) {
    BN_free(curve_p);
    BN_free(curve_a);
    BN_free(curve_b);
    BN_free(curve_n);
    BN_free(curve_Gx);
    BN_free(curve_Gy);
}

void bin_to_hex(const unsigned char *bin, int len, char *hex) {
    for (int i = 0; i < len; i++) {
        sprintf(hex + (i * 2), "%02x", bin[i]);
    }
    hex[len * 2] = '\0';
}

// RIPEMD160 using EVP (OpenSSL 3.0)
int compute_ripemd160(const unsigned char *data, size_t len, unsigned char *out) {
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    if (!ctx) return 0;
    
    EVP_MD *md = EVP_MD_fetch(NULL, "RIPEMD160", NULL);
    if (!md) {
        EVP_MD_CTX_free(ctx);
        return 0;
    }
    
    unsigned int out_len;
    int result = EVP_DigestInit_ex(ctx, md, NULL) &&
                 EVP_DigestUpdate(ctx, data, len) &&
                 EVP_DigestFinal_ex(ctx, out, &out_len);
    
    EVP_MD_free(md);
    EVP_MD_CTX_free(ctx);
    return result;
}

// SHA256 using EVP
int compute_sha256(const unsigned char *data, size_t len, unsigned char *out) {
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    if (!ctx) return 0;
    
    unsigned int out_len;
    int result = EVP_DigestInit_ex(ctx, EVP_sha256(), NULL) &&
                 EVP_DigestUpdate(ctx, data, len) &&
                 EVP_DigestFinal_ex(ctx, out, &out_len);
    
    EVP_MD_CTX_free(ctx);
    return result;
}

// HASH160 = RIPEMD160(SHA256(data))
int compute_hash160(const unsigned char *pubkey, int pubkey_len, unsigned char *hash160) {
    unsigned char sha256_hash[32];
    
    if (!compute_sha256(pubkey, pubkey_len, sha256_hash)) return 0;
    if (!compute_ripemd160(sha256_hash, 32, hash160)) return 0;
    
    return 1;
}

// Hash160 to Bitcoin Address
void hash160_to_address(const unsigned char *hash160, char *address) {
    unsigned char versioned[21];
    unsigned char checksum_full[32];
    unsigned char checksum_hash[32];
    unsigned char binary[25];
    
    versioned[0] = 0x00;
    memcpy(versioned + 1, hash160, 20);
    
    compute_sha256(versioned, 21, checksum_full);
    compute_sha256(checksum_full, 32, checksum_hash);
    
    memcpy(binary, versioned, 21);
    memcpy(binary + 21, checksum_hash, 4);
    
    const char *base58_chars = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    char temp[50];
    int temp_len = 0;
    
    BIGNUM *bn = BN_new();
    BIGNUM *bn58 = BN_new();
    BIGNUM *bn0 = BN_new();
    BIGNUM *dv = BN_new();
    BIGNUM *rem = BN_new();
    BN_CTX *ctx = BN_CTX_new();
    
    BN_bin2bn(binary, 25, bn);
    BN_set_word(bn58, 58);
    BN_zero(bn0);
    
    while (BN_cmp(bn, bn0) > 0) {
        BN_div(dv, rem, bn, bn58, ctx);
        temp[temp_len++] = base58_chars[BN_get_word(rem)];
        BN_copy(bn, dv);
    }
    
    for (int i = 0; i < 25 && binary[i] == 0; i++) {
        temp[temp_len++] = '1';
    }
    
    for (int i = 0; i < temp_len; i++) {
        address[i] = temp[temp_len - 1 - i];
    }
    address[temp_len] = '\0';
    
    BN_free(bn);
    BN_free(bn58);
    BN_free(bn0);
    BN_free(dv);
    BN_free(rem);
    BN_CTX_free(ctx);
}

// secp256k1 point multiplication
int point_multiply(const BIGNUM *privkey, unsigned char *pubkey_out, int *pubkey_len) {
    BN_CTX *ctx = BN_CTX_new();
    if (!ctx) return 0;
    
    BN_CTX_start(ctx);
    
    BIGNUM *Rx = BN_CTX_get(ctx);
    BIGNUM *Ry = BN_CTX_get(ctx);
    BIGNUM *Px = BN_CTX_get(ctx);
    BIGNUM *Py = BN_CTX_get(ctx);
    BIGNUM *temp1 = BN_CTX_get(ctx);
    BIGNUM *temp2 = BN_CTX_get(ctx);
    BIGNUM *lambda = BN_CTX_get(ctx);
    BIGNUM *newX = BN_CTX_get(ctx);
    BIGNUM *newY = BN_CTX_get(ctx);
    BIGNUM *two = BN_CTX_get(ctx);
    BIGNUM *three = BN_CTX_get(ctx);
    
    if (!three) {
        BN_CTX_end(ctx);
        BN_CTX_free(ctx);
        return 0;
    }
    
    BN_set_word(two, 2);
    BN_set_word(three, 3);
    
    BN_zero(Rx);
    BN_zero(Ry);
    
    BN_copy(Px, curve_Gx);
    BN_copy(Py, curve_Gy);
    
    int first_add = 1;
    int num_bits = BN_num_bits(privkey);
    
    for (int i = 0; i < num_bits; i++) {
        if (BN_is_bit_set(privkey, i)) {
            if (first_add) {
                BN_copy(Rx, Px);
                BN_copy(Ry, Py);
                first_add = 0;
            } else {
                if (BN_cmp(Rx, Px) == 0 && BN_cmp(Ry, Py) == 0) {
                    BN_mod_sqr(temp1, Rx, curve_p, ctx);
                    BN_mod_mul(temp1, temp1, three, curve_p, ctx);
                    BN_mod_add(temp1, temp1, curve_a, curve_p, ctx);
                    BN_mod_mul(temp2, two, Ry, curve_p, ctx);
                    BN_mod_inverse(temp2, temp2, curve_p, ctx);
                    BN_mod_mul(lambda, temp1, temp2, curve_p, ctx);
                } else {
                    BN_mod_sub(temp1, Py, Ry, curve_p, ctx);
                    BN_mod_sub(temp2, Px, Rx, curve_p, ctx);
                    BN_mod_inverse(temp2, temp2, curve_p, ctx);
                    BN_mod_mul(lambda, temp1, temp2, curve_p, ctx);
                }
                
                BN_mod_sqr(newX, lambda, curve_p, ctx);
                BN_mod_sub(newX, newX, Rx, curve_p, ctx);
                BN_mod_sub(newX, newX, Px, curve_p, ctx);
                
                BN_mod_sub(temp1, Rx, newX, curve_p, ctx);
                BN_mod_mul(newY, lambda, temp1, curve_p, ctx);
                BN_mod_sub(newY, newY, Ry, curve_p, ctx);
                
                BN_copy(Rx, newX);
                BN_copy(Ry, newY);
            }
        }
        
        if (i < num_bits - 1) {
            BN_mod_sqr(temp1, Px, curve_p, ctx);
            BN_mod_mul(temp1, temp1, three, curve_p, ctx);
            BN_mod_add(temp1, temp1, curve_a, curve_p, ctx);
            BN_mod_mul(temp2, two, Py, curve_p, ctx);
            BN_mod_inverse(temp2, temp2, curve_p, ctx);
            BN_mod_mul(lambda, temp1, temp2, curve_p, ctx);
            
            BN_mod_sqr(newX, lambda, curve_p, ctx);
            BN_mod_sub(newX, newX, Px, curve_p, ctx);
            BN_mod_sub(newX, newX, Px, curve_p, ctx);
            
            BN_mod_sub(temp1, Px, newX, curve_p, ctx);
            BN_mod_mul(newY, lambda, temp1, curve_p, ctx);
            BN_mod_sub(newY, newY, Py, curve_p, ctx);
            
            BN_copy(Px, newX);
            BN_copy(Py, newY);
        }
    }
    
    unsigned char x_bytes[32];
    memset(x_bytes, 0, 32);
    int x_len = BN_num_bytes(Rx);
    BN_bn2bin(Rx, x_bytes + (32 - x_len));
    
    pubkey_out[0] = BN_is_odd(Ry) ? 0x03 : 0x02;
    memcpy(pubkey_out + 1, x_bytes, 32);
    *pubkey_len = 33;
    
    BN_CTX_end(ctx);
    BN_CTX_free(ctx);
    return 1;
}

// Worker thread
void *search_thread(void *arg) {
    ThreadData *data = (ThreadData *)arg;
    
    BIGNUM *current = BN_dup(data->start);
    BIGNUM *one = BN_new();
    BN_one(one);
    
    unsigned char pubkey[65];
    int pubkey_len;
    unsigned char hash160[20];
    char hash160_hex[41];
    char address[50];
    unsigned long long local_count = 0;
    
    while (BN_cmp(current, data->end) <= 0 && !found) {
        if (point_multiply(current, pubkey, &pubkey_len)) {
            if (compute_hash160(pubkey, pubkey_len, hash160)) {
                bin_to_hex(hash160, 20, hash160_hex);
                
                if (strcasecmp(hash160_hex, target_hash160) == 0) {
                    found = 1;
                    
                    char *pk_hex = BN_bn2hex(current);
                    hash160_to_address(hash160, address);
                    
                    printf("\n\n");
                    printf("=============================================\n");
                    printf("            !!! KEY FOUND !!!\n");
                    printf("=============================================\n");
                    printf("Private Key : %s\n", pk_hex);
                    printf("Hash160     : %s\n", hash160_hex);
                    printf("Address     : %s\n", address);
                    printf("Thread      : %d\n", data->thread_id);
                    printf("=============================================\n");
                    
                    FILE *f = fopen("found_keys.txt", "a");
                    if (f) {
                        time_t now = time(NULL);
                        fprintf(f, "Time: %s", ctime(&now));
                        fprintf(f, "Private Key: %s\n", pk_hex);
                        fprintf(f, "Hash160: %s\n", hash160_hex);
                        fprintf(f, "Address: %s\n", address);
                        fprintf(f, "---\n");
                        fclose(f);
                    }
                    
                    OPENSSL_free(pk_hex);
                    break;
                }
            }
        }
        
        BN_add(current, current, one);
        local_count++;
        
        if (local_count % 500 == 0) {
            pthread_mutex_lock(&lock);
            total_keys += 500;
            pthread_mutex_unlock(&lock);
        }
    }
    
    pthread_mutex_lock(&lock);
    total_keys += local_count % 500;
    pthread_mutex_unlock(&lock);
    
    BN_free(current);
    BN_free(one);
    return NULL;
}

// Status thread (no pthread_cancel needed)
void *status_thread(void *arg) {
    (void)arg;
    
    while (!found && !stop_status) {
        sleep(2);
        if (found || stop_status) break;
        
        pthread_mutex_lock(&lock);
        unsigned long long keys = total_keys;
        pthread_mutex_unlock(&lock);
        
        time_t now = time(NULL);
        double elapsed = difftime(now, start_time);
        double speed = (elapsed > 0) ? keys / elapsed : 0;
        
        printf("\r[+] Keys: %llu | Speed: %.0f k/s | Time: %.0fs    ", 
               keys, speed, elapsed);
        fflush(stdout);
    }
    return NULL;
}

// Address to Hash160
int address_to_hash160(const char *address, char *hash160_hex) {
    const char *base58_chars = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    
    BIGNUM *bn = BN_new();
    BIGNUM *bn58 = BN_new();
    BIGNUM *temp = BN_new();
    BN_CTX *ctx = BN_CTX_new();
    
    BN_zero(bn);
    BN_set_word(bn58, 58);
    
    for (int i = 0; address[i]; i++) {
        char *pos = strchr(base58_chars, address[i]);
        if (!pos) {
            BN_free(bn);
            BN_free(bn58);
            BN_free(temp);
            BN_CTX_free(ctx);
            return 0;
        }
        BN_mul(temp, bn, bn58, ctx);
        BN_add_word(temp, pos - base58_chars);
        BN_copy(bn, temp);
    }
    
    unsigned char binary[25];
    memset(binary, 0, 25);
    int len = BN_num_bytes(bn);
    if (len > 25) len = 25;
    BN_bn2bin(bn, binary + (25 - len));
    
    bin_to_hex(binary + 1, 20, hash160_hex);
    
    BN_free(bn);
    BN_free(bn58);
    BN_free(temp);
    BN_CTX_free(ctx);
    return 1;
}

void print_banner(void) {
    printf("\n");
    printf("  ╔══════════════════════════════════════════╗\n");
    printf("  ║      BTC Key Hunter for Termux           ║\n");
    printf("  ║         OpenSSL 3.0 Compatible           ║\n");
    printf("  ╚══════════════════════════════════════════╝\n");
    printf("\n");
}

int main(void) {
    print_banner();
    
    char start_hex[65], end_hex[65], target_input[100];
    
    printf("[?] Range START (hex): ");
    scanf("%64s", start_hex);
    
    printf("[?] Range END (hex): ");
    scanf("%64s", end_hex);
    
    printf("[?] Target (address or hash160): ");
    scanf("%99s", target_input);
    
    printf("[?] Threads (1-8): ");
    scanf("%d", &num_threads);
    
    if (num_threads < 1) num_threads = 1;
    if (num_threads > 8) num_threads = 8;
    
    init_curve_params();
    
    if (strlen(target_input) < 40) {
        if (!address_to_hash160(target_input, target_hash160)) {
            printf("[!] Invalid address\n");
            free_curve_params();
            return 1;
        }
        printf("[+] Hash160: %s\n", target_hash160);
    } else {
        strncpy(target_hash160, target_input, 40);
        target_hash160[40] = '\0';
    }
    
    range_start = BN_new();
    range_end = BN_new();
    range_per_thread = BN_new();
    
    BN_hex2bn(&range_start, start_hex);
    BN_hex2bn(&range_end, end_hex);
    
    BIGNUM *total_range = BN_new();
    BN_CTX *ctx = BN_CTX_new();
    BN_sub(total_range, range_end, range_start);
    
    BIGNUM *bn_threads = BN_new();
    BN_set_word(bn_threads, num_threads);
    BN_div(range_per_thread, NULL, total_range, bn_threads, ctx);
    
    char *start_str = BN_bn2hex(range_start);
    char *end_str = BN_bn2hex(range_end);
    
    printf("\n[*] Start:   0x%s\n", start_str);
    printf("[*] End:     0x%s\n", end_str);
    printf("[*] Target:  %s\n", target_hash160);
    printf("[*] Threads: %d\n", num_threads);
    printf("\n[*] Searching...\n\n");
    
    OPENSSL_free(start_str);
    OPENSSL_free(end_str);
    
    pthread_mutex_init(&lock, NULL);
    
    pthread_t *threads = malloc(sizeof(pthread_t) * num_threads);
    ThreadData *thread_data = malloc(sizeof(ThreadData) * num_threads);
    
    start_time = time(NULL);
    
    BIGNUM *thread_start = BN_dup(range_start);
    BIGNUM *one = BN_new();
    BN_one(one);
    
    for (int i = 0; i < num_threads; i++) {
        thread_data[i].thread_id = i;
        thread_data[i].start = BN_dup(thread_start);
        
        if (i == num_threads - 1) {
            thread_data[i].end = BN_dup(range_end);
        } else {
            thread_data[i].end = BN_new();
            BN_add(thread_data[i].end, thread_start, range_per_thread);
        }
        
        BN_add(thread_start, thread_data[i].end, one);
        pthread_create(&threads[i], NULL, search_thread, &thread_data[i]);
    }
    
    pthread_t status_tid;
    pthread_create(&status_tid, NULL, status_thread, NULL);
    
    for (int i = 0; i < num_threads; i++) {
        pthread_join(threads[i], NULL);
    }
    
    // Stop status thread gracefully (no pthread_cancel)
    stop_status = 1;
    pthread_join(status_tid, NULL);
    
    time_t end_time = time(NULL);
    double total_time = difftime(end_time, start_time);
    
    if (!found) {
        printf("\n\n[!] Not found in range.\n");
    }
    
    printf("[*] Time: %.0f sec | Keys: %llu\n", total_time, total_keys);
    
    for (int i = 0; i < num_threads; i++) {
        BN_free(thread_data[i].start);
        BN_free(thread_data[i].end);
    }
    
    free(threads);
    free(thread_data);
    BN_free(range_start);
    BN_free(range_end);
    BN_free(range_per_thread);
    BN_free(total_range);
    BN_free(bn_threads);
    BN_free(thread_start);
    BN_free(one);
    BN_CTX_free(ctx);
    free_curve_params();
    pthread_mutex_destroy(&lock);
    
    return 0;
}
