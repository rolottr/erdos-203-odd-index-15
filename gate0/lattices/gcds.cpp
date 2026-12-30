#include <gmpxx.h>
#include <array>
#include <iostream>
#include <stdexcept>
using Z = mpz_class;
using Vector = std::array<long, 2>;

Z relation(Vector v) {
    Z a, b;
    mpz_ui_pow_ui(a.get_mpz_t(), 3, std::max(v[1], 0L));
    mpz_ui_pow_ui(b.get_mpz_t(), 3, std::max(-v[1], 0L));
    return abs((a << std::max(v[0], 0L)) - (b << std::max(-v[0], 0L)));
}

void check(long u, long v, long w, Vector x, Vector y) {
    for (Vector t : {x,y}) {
        if (t[1]%w || (Z(t[0])-Z(v)*(t[1]/w))%u != 0)
            throw std::runtime_error("basis outside lattice");
    }
    if (abs(Z(x[0])*y[1]-Z(y[0])*x[1]) != Z(u)*w)
        throw std::runtime_error("wrong index");
    Z a = relation(x), b = relation(y);
    std::cout << u << ',' << v << ',' << w << ' ' << gcd(a,b) << '\n';
}

int main() {
    check(1244880, 0, 21677040, {1244880,0}, {0,21677040});
    check(5354228880, 4685970240, 5040, {-841680,-3311280}, {7318080,-3270960});
}
