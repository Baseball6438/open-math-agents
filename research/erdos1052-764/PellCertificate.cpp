#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <stdexcept>

// Return the trace of z^k modulo C, given the trace of a norm-one unit z.
// The pair (trace(z^k), trace(z^(k+1))) uses only modular products.
mpz_class trace_power(const mpz_class& trace, const mpz_class& k, const mpz_class& C) {
    mpz_class a = 2, b = trace, cross;
    for (size_t j = mpz_sizeinbase(k.get_mpz_t(), 2); j-- > 0;) {
        cross = (a * b - trace) % C;
        if (mpz_tstbit(k.get_mpz_t(), j)) {
            b = (b * b - 2) % C;
            a = cross;
        } else {
            a = (a * a - 2) % C;
            b = cross;
        }
    }
    if (a < 0) a += C;
    return a;
}

int main(int argc, char** argv) {
    int bound = argc > 1 ? std::stoi(argv[1]) : 100000;
    if (bound < 2) throw std::invalid_argument("bound must be at least 2");
    mpz_class C;
    mpz_ui_pow_ui(C.get_mpz_t(), 3, 764);
    C = (C + 1) / 82;
    const mpz_class max_successor = C + 1;
    std::vector<bool> composite(bound + 1);
    mpz_class trace = 48;
    size_t bits = 0, primes = 0;
    for (int q = 2; q <= bound; ++q) {
        if (composite[q]) continue;
        if (q <= bound / q) for (int k = q*q; k <= bound; k += q) composite[k] = true;
        // Every q-primary component of an integer at most C+1 divides this power.
        mpz_class cap;
        unsigned long low = 0, high = mpz_sizeinbase(C.get_mpz_t(), 2) + 1;
        while (low + 1 < high) {
            unsigned long mid = (low + high) / 2;
            mpz_ui_pow_ui(cap.get_mpz_t(), q, mid);
            if (cap <= max_successor) low = mid; else high = mid;
        }
        mpz_ui_pow_ui(cap.get_mpz_t(), q, low);
        if (cap > max_successor || cap * q <= max_successor) throw std::logic_error("bad cap");
        trace = trace_power(trace, cap, C);
        bits += mpz_sizeinbase(cap.get_mpz_t(), 2);
        ++primes;
    }
    mpz_class g = gcd(C, trace - 2);
    std::cout << "bound " << bound << "\nprimes " << primes << "\nprocessed_bits " << bits
              << "\ntrace " << trace << "\ngcd(C,trace-2) " << g << "\n";
}
