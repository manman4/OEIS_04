\\ a(0) = 1; a(n) = (1/n) * Sum_{k=1..n} (4*k/3 - n) * binomial(9*k,k) * a(n-k).
a(n) = if(n==0, 1, 1/n * sum(k=1, n, (4*k/3 - n) * binomial(9*k,k) * a(n-k) ));
for(n=0, 15, print1(a(n), ", "));