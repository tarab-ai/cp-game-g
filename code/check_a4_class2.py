"""Check the 'm in class 2' case of Lemma 6 (Class 4, condition (a)).

From the game definition only: a move from n uses a divisor d of n with 1 < d < n
and goes to n - d or n - 2d, provided the result is >= 1.  We list every n (up to a
bound far beyond any possible preimage of 2 or 8) that has a legal move to m = 2 or
m = 8, with the divisor used, and then those n that are = 4 (mod 6).
"""
B = 2000
pre = {}
for n in range(2, B):
    for d in range(2, n):
        if n % d:
            continue
        for m in (n - d, n - 2 * d):
            if m in (2, 8):
                pre.setdefault(n, set()).add((d, m))
print("n with a move to 2 or 8:", sorted(pre))
for n in sorted(pre):
    print(f"  n={n:3d} (n mod 6 = {n % 6}): (d, m) = {sorted(pre[n])}")
print("those with n = 4 (mod 6):", [n for n in sorted(pre) if n % 6 == 4])
print("is 18 among them:", 18 in pre)
