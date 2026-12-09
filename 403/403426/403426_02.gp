\\ G.f.: 1/(1 - 25*x*g^24)^(1/5) where g = 1+x*g^25.
my(N=30, x='x+O('x^N), g=sum(k=0, N, binomial(25*k, k)/(24*k+1)*x^k)); Vec( g )
my(N=30, x='x+O('x^N), g=sum(k=0, N, binomial(25*k, k)/(24*k+1)*x^k)); Vec( 1+x*g^25 - g )
my(N=30, x='x+O('x^N), g=sum(k=0, N, binomial(25*k, k)/(24*k+1)*x^k)); Vec( 1/(1 - 25*x*g^24)^(1/5) )
\\ G.f.: ( g/(25-24*g) )^(1/5) where g = 1+x*g^25.
my(N=30, x='x+O('x^N), g=sum(k=0, N, binomial(25*k, k)/(24*k+1)*x^k)); Vec( 1/(1 - 25*x*g^24)^(1/5) - ( g/(25-24*g) )^(1/5) )

