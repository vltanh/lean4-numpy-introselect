// Minimal stand-alone harness for the two BSD-licensed NumPy kernel extracts.
// All inputs in this experiment are finite, distinct, and fit in a double.
#include <cstddef>
#include <cstdint>
#include <type_traits>
#include <utility>
#include <numeric>
#define NPY_NO_EXPORT
#define NPY_MAX_PIVOT_STACK 50
using npy_intp = std::int64_t;
static inline int npy_get_msb(npy_intp x) {
    return 63 - __builtin_clzll(static_cast<unsigned long long>(x));
}
struct Counter {
    static thread_local std::int64_t calls;
    static bool less(double a, double b) { ++calls; return a < b; }
};
thread_local std::int64_t Counter::calls = 0;
namespace original {
#include "kernel-1.24.2.inc"
}
namespace current_test {
#include "kernel-2.3.5.inc"
}
extern "C" std::int64_t evaluate(double* v, npy_intp n, npy_intp* ks, int nk,
                                  npy_intp* indices, int old) {
    Counter::calls=0;
    npy_intp pivots[NPY_MAX_PIVOT_STACK], npiv=0;
    if (indices) std::iota(indices,indices+n,npy_intp{0});
    for (int i=0; i<nk; ++i) {
        if (indices) {
            auto fn = old ? original::introselect_<Counter,true,double>
                          : current_test::introselect_<Counter,true,double>;
            fn(v,indices,n,ks[i],pivots,&npiv);
        } else {
            auto fn = old ? original::introselect_<Counter,false,double>
                          : current_test::introselect_<Counter,false,double>;
            fn(v,nullptr,n,ks[i],pivots,&npiv);
        }
    }
    return Counter::calls;
}
