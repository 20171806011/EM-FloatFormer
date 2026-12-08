#include <stddef.h>
#include <stdint.h>

void selected_edges(const float *h, const float *d, const int32_t *is,
                    const int32_t *js, size_t len, size_t count, float *out) {
    for (size_t e = 0; e < count; ++e) {
        const float *a = h + (size_t)is[e]*len;
        const float *b = d + (size_t)js[e]*len;
        float sum = 0.0f;
        for (size_t t = 0; t < len; ++t) sum += a[t]*b[t];
        out[e] = sum;
    }
}
