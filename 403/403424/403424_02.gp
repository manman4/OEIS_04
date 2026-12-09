\\ G.f.: 1/(1 - 16*x*g^15)^(1/8) where g = 1+x*g^16.
my(N=30, x='x+O('x^N), g=sum(k=0, N, binomial(16*k, k)/(15*k+1)*x^k)); Vec( g )
my(N=30, x='x+O('x^N), g=sum(k=0, N, binomial(16*k, k)/(15*k+1)*x^k)); Vec( 1+x*g^16 - g )
my(N=30, x='x+O('x^N), g=sum(k=0, N, binomial(16*k, k)/(15*k+1)*x^k)); Vec( 1/(1 - 16*x*g^15)^(1/8) )
\\ G.f.: ( g/(16-15*g) )^(1/8) where g = 1+x*g^16.
my(N=30, x='x+O('x^N), g=sum(k=0, N, binomial(16*k, k)/(15*k+1)*x^k)); Vec( 1/(1 - 16*x*g^15)^(1/8) - ( g/(16-15*g) )^(1/8) )

