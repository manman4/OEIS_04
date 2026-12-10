\\ Expansion of (Sum_{k>=0} binomial(2*k,k)^4 * x^k)^(1/8).
my(N=20, x='x+O('x^N)); Vec(sum(k=0, N, binomial(2*k, k)^4*x^k)^(1/8))


