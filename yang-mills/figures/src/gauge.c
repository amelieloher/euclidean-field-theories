/* SU(2) lattice gauge theory in dimension four. Links are unit quaternions u[site][direction][4]. Heat bath, overrelaxation, and the Wilson flow. */
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef float q[4];
static int L, V; static int *up, *dn;
static inline void mul(const q a, const q b, q r) { r[0]=a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3]; r[1]=a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2]; r[2]=a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1]; r[3]=a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]; }
static inline void cj(const q a, q r) { r[0]=a[0]; r[1]=-a[1]; r[2]=-a[2]; r[3]=-a[3]; }
static inline double rnd(uint64_t *s) { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; return ((*s >> 11) + 0.5) / 9007199254740992.0; }
void init(int l) { L = l; V = l*l*l*l; up = malloc(4*V*sizeof(int)); dn = malloc(4*V*sizeof(int));
  for (int x = 0; x < V; x++) for (int m = 0, p = 1; m < 4; m++, p *= L) { int c = (x/p) % L; up[4*x+m] = x + ((c+1)%L - c)*p; dn[4*x+m] = x + ((c+L-1)%L - c)*p; } }
/* s is the sum of the six products which complete the link (x,m) to a plaquette */
static void staple(q *u, int x, int m, q s) { memset(s, 0, sizeof(q)); q a, b, c;
  for (int n = 0; n < 4; n++) if (n != m) { int y = dn[4*x+n];
    cj(u[4*up[4*x+n]+m], a); mul(u[4*up[4*x+m]+n], a, b); cj(u[4*x+n], a); mul(b, a, c); for (int i = 0; i < 4; i++) s[i] += c[i];
    cj(u[4*up[4*y+m]+n], a); cj(u[4*y+m], b); mul(a, b, c); mul(c, u[4*y+n], b); for (int i = 0; i < 4; i++) s[i] += b[i]; } }
void sweep(q *u, double beta, int over, uint64_t seed) {
  for (int m = 0; m < 4; m++) for (int par = 0; par < 2; par++) {
    #pragma omp parallel for schedule(static)
    for (int x = 0; x < V; x++) { int c = 0; for (int i = 0, p = 1; i < 4; i++, p *= L) c += (x/p) % L; if ((c & 1) != par) continue;
      uint64_t r = (seed*2654435761u + 8*(uint64_t)x + 2*m + par) * 0x9E3779B97F4A7C15ull | 1; for (int i = 0; i < 6; i++) rnd(&r);
      q s, d, w; staple(u, x, m, s); double k = sqrt(s[0]*s[0]+s[1]*s[1]+s[2]*s[2]+s[3]*s[3]); if (k < 1e-6) continue; for (int i = 0; i < 4; i++) s[i] /= k; cj(s, d);
      if (over) { q t; cj(u[4*x+m], w); mul(d, w, t); mul(t, d, u[4*x+m]); }                       /* u -> d u^-1 d keeps the energy */
      else { double al = beta*k, a0, e; do { double r1 = log(rnd(&r)), r2 = cos(2*M_PI*rnd(&r)), r3 = log(rnd(&r)); e = -(r1*r2*r2 + r3)/al; double z = rnd(&r); a0 = 1 - e; if (z*z <= 1 - e/2) break; } while (1);
        double z = 2*rnd(&r)-1, f = 2*M_PI*rnd(&r), n = sqrt(fmax(0, 1-a0*a0)), t = sqrt(1-z*z); q g = {a0, n*t*cos(f), n*t*sin(f), n*z}; mul(g, d, u[4*x+m]); }
      double h = 0; for (int i = 0; i < 4; i++) h += u[4*x+m][i]*u[4*x+m][i]; h = 1/sqrt(h); for (int i = 0; i < 4; i++) u[4*x+m][i] *= h; } } }
/* one step of the flow dU/dt = -(imaginary part of U*staple) U, third order Runge-Kutta */
void flow(q *u, double eps) { size_t n = 4*(size_t)V; float *z = calloc(3*n, sizeof(float)), *y = malloc(3*n*sizeof(float)); double a[3] = {-17./36, 8./9, 3./4}, first = 1./4;
  for (int k = 0; k < 3; k++) {
    #pragma omp parallel for schedule(static)
    for (size_t l = 0; l < n; l++) { q s, p; staple(u, l/4, l%4, s); mul(u[l], s, p); for (int i = 0; i < 3; i++) y[3*l+i] = -p[i+1]; }
    #pragma omp parallel for schedule(static)
    for (size_t l = 0; l < n; l++) { float *Z = z+3*l, *Y = y+3*l; double c[3]; for (int i = 0; i < 3; i++) { if (k == 0) { c[i] = first*Y[i]; Z[i] = -17./36*Y[i]; } else if (k == 1) { c[i] = 8./9*Y[i] + Z[i]; Z[i] = -c[i]; } else c[i] = a[2]*Y[i] + Z[i]; c[i] *= eps; }
      double t = sqrt(c[0]*c[0]+c[1]*c[1]+c[2]*c[2]), f = t > 1e-9 ? sin(t)/t : 1; q g = {cos(t), f*c[0], f*c[1], f*c[2]}, w; mul(g, u[l], w); double h = 0; for (int i = 0; i < 4; i++) h += (double)w[i]*w[i]; h = 1/sqrt(h); for (int i = 0; i < 4; i++) u[l][i] = w[i]*h; } }
  free(z); free(y); }
/* energy density 4*sum(1 - Re P), written with the imaginary part of P, over the six plaquettes at x */
void energy(q *u, double *e) {
  #pragma omp parallel for schedule(static)
  for (int x = 0; x < V; x++) { e[x] = 0; for (int m = 0; m < 4; m++) for (int n = m+1; n < 4; n++) { q a, b, c, d; mul(u[4*x+m], u[4*up[4*x+m]+n], a); cj(u[4*up[4*x+n]+m], b); mul(a, b, c); cj(u[4*x+n], b); mul(c, b, d); e[x] += 4*((double)d[1]*d[1] + (double)d[2]*d[2] + (double)d[3]*d[3])/(1 + d[0]); } } }
