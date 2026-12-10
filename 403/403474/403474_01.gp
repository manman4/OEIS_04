\\ Expansion of (Sum_{k>=0} binomial(5*k,k)^2 * x^k)^(1/5).
my(N=20, x='x+O('x^N)); Vec(sum(k=0, N, binomial(5*k, k)^2*x^k)^(1/5))


