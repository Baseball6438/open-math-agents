#include "PellTrace.hpp"
#include <iostream>
#include <vector>
#include <stdexcept>
#include <numeric>

// Search all q whose successor could have only primes through cutoff, with
// each prime above 3 simple. Including composite pseudoprimes is harmless.
int main(int argc, char** argv) {
    const int cutoff = argc > 1 ? std::stoi(argv[1]) : 13;
    const int bound = 1000000;
    if (cutoff < 3 || cutoff > 29) throw std::invalid_argument("cutoff outside 3..29");
    mpz_class C;
    mpz_ui_pow_ui(C.get_mpz_t(),3,764);
    C = (C+1)/82;
    const mpz_class ceiling = C+2;
    std::vector<bool> composite(bound+1);
    mpz_class trace = 48, wheel = 1;
    std::vector<mpz_class> divisors{1};
    for (int l = 2; l <= bound; ++l) {
        if (composite[l]) continue;
        if (l <= bound/l) for (int m=l*l; m<=bound; m+=l) composite[m]=true;
        mpz_class exponent=l;
        if (l<=3) while (exponent*l <= C+1) exponent*=l;
        trace=trace_power(trace,exponent,C);
        if (l<=1000) wheel*=l;
        if (l>3 && l<=cutoff) {
            size_t n=divisors.size();
            for (size_t i=0; i<n; ++i) divisors.push_back(divisors[i]*l);
        }
    }
    std::cout << "first cutoff " << bound << "\nsecond cutoff " << cutoff << "\n";
    std::cout << "trace after small primes " << trace << std::endl;
    size_t candidates=0, survivors=0;
    mpz_class q, fermat, common, base=2, qminus1;
    for (const mpz_class& d : divisors) {
        for (mpz_class x=2*d; x<=ceiling; x*=3) {
            for (mpz_class t=x; t<=ceiling; t*=2) {
                q=t-1;
                if (q<=bound) continue;
                ++candidates;
                mpz_gcd(common.get_mpz_t(),q.get_mpz_t(),wheel.get_mpz_t());
                if (common!=1) continue;
                qminus1=q-1;
                mpz_powm(fermat.get_mpz_t(),base.get_mpz_t(),qminus1.get_mpz_t(),q.get_mpz_t());
                if (fermat!=1) continue;
                ++survivors;
                trace=trace_power(trace,q,C);
            }
        }
    }
    std::cout << "candidates " << candidates << "\nretained " << survivors
              << "\nfinal trace " << trace << "\ngcd(C,trace-2) " << gcd(C,trace-2) << "\n";
}
