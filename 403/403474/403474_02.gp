\\ a(0) = 1; a(n) = (1/n) * Sum_{k=1..n} (6*k/5 - n) * binomial(5*k,k)^2 * a(n-k).
a(n) = if(n==0, 1, 1/n * sum(k=1, n, (6*k/5 - n) * binomial(5*k,k)^2 * a(n-k) ));
for(n=0, 15, print1(a(n), ", "));