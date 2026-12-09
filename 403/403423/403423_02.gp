\\ G.f.: 1/(1 - 9*x*g^8)^(1/3) where g = 1+x*g^9 is the g.f. of A059967.
my(N=30, x='x+O('x^N), g=sum(k=0, N, binomial(9*k, k)/(8*k+1)*x^k)); Vec( g )
my(N=30, x='x+O('x^N), g=sum(k=0, N, binomial(9*k, k)/(8*k+1)*x^k)); Vec( 1+x*g^9 - g )
my(N=30, x='x+O('x^N), g=sum(k=0, N, binomial(9*k, k)/(8*k+1)*x^k)); Vec( 1/(1 - 9*x*g^8)^(1/3) )
\\ G.f.: ( g/(9-8*g) )^(1/3) where g = 1+x*g^9 is the g.f. of A059967.
my(N=30, x='x+O('x^N), g=sum(k=0, N, binomial(9*k, k)/(8*k+1)*x^k)); Vec( 1/(1 - 9*x*g^8)^(1/3) - ( g/(9-8*g) )^(1/3) )

