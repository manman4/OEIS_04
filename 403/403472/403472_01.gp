\\ Expansion of (Sum_{k>=0} binomial(3*k,k)^2 * x^k)^(1/3).
my(N=20, x='x+O('x^N)); Vec(sum(k=0, N, binomial(3*k, k)^2*x^k)^(1/3))


