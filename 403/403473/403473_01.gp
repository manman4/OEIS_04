\\ Expansion of (Sum_{k>=0} binomial(4*k,k)^2 * x^k)^(1/8).
my(N=20, x='x+O('x^N)); Vec(sum(k=0, N, binomial(4*k, k)^2*x^k)^(1/8))


