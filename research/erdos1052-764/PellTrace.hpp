#pragma once
#include <gmpxx.h>

// Return the trace of z^k modulo C, given the trace of a norm-one unit z.
// The pair (trace(z^k), trace(z^(k+1))) uses only modular products.
inline mpz_class trace_power(const mpz_class& trace, const mpz_class& k, const mpz_class& C) {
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

