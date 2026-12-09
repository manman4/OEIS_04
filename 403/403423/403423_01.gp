\\ Expansion of (Sum_{k>=0} binomial(8*k,k) * x^k)^(1/4).
my(N=20, x='x+O('x^N)); Vec(sum(k=0, N, binomial(8*k, k)*x^k)^(1/4))


