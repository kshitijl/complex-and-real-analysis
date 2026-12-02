#set page(numbering: "1")
#import "@preview/ctheorems:1.1.3": *
#import "@preview/physica:0.9.7": evaluated

#show: thmrules
#let lemma = thmbox("lemma", "Lemma", base: none)
#let theorem = thmbox("theorem", "Theorem", base: none)
#let definition = thmbox("definition", "Definition", base: none)
#let problem = thmbox("problem", "Problem", base: none)
#let proof = thmproof("proof", "Proof")
#let remark = thmbox("remark", "Remark")
#set math.mat(delim: "[")
#set math.equation(numbering: "(1)")
#let gen(x) = $chevron.l #x chevron.r$

#show math.equation: it => {
  if it.block and not it.has("label") and it.numbering != none {
    counter(math.equation).update(v => v - 1)
    
    // Fix: Create a dictionary of fields, remove 'body', 
    // and pass 'it.body' positionally.
    let fields = it.fields()
    let _ = fields.remove("body") 
    
    math.equation(it.body, ..fields, numbering: none)
  } else {
    it
  }
}

#show heading.where(level: 1): it => {
  pagebreak(weak: true)
  it
}

#outline(depth: 1)

Exercises are from Joseph Silverman's _Abstract Algebra: An Integrated Approach_, First Edition.

= Problem 1: Left and right cosets of subgroups
In Example 2.46 on pp. 48-49, Silverman shows you how $D_3$ is partitioned into left cosets of the subgroup ${e,f_1}$, and how it's partitioned into left cosets of the subgroup ${e,r_1,r_2}$. Work out what the partition of $D_3$ into right cosets looks like for each of these cases. You should notice something different between the two subgroups; what is it?

The right cosets of the subgroup ${e, f_1}$ are
$
  {e,f_1}e   &= {e,f_1}\
  {e,f_1}r_1 &= {r_1,f_3} \
  {e,f_1}r_2 &= {r_2,f_2} \
  {e,f_1}f_1 &= {f_1,e} \
  {e,f_1}f_2 &= {f_2, r_2} \
  {e,f_1}f_3 &= {f_3, r_1}.
$

The distinct ones are
$
  {e,f_1}, quad {f_2,r_2}, quad "and" {f_3,r_1} .
$

The right cosets of ${e,r_1,r_2}$ are
$
  {e,r_1,r_2}e   &= {e,r_1,r_2} \
  {e,r_1,r_2}r_1 &= {r_1,r_2,e} \
  {e,r_1,r_2}r_2 &= {r_2,e,r_1} \
  {e,r_1,r_2}f_1 &= {f_1,f_2,f_3} \
  {e,r_1,r_2}f_2 &= {f_2,f_3,f_1} \
  {e,r_1,r_2}f_3 &= {f_3,f_1,f_2}.
$

The distinct ones are
$
  {e,r_1,r_2} "and" {f_1, f_2, f_3} .
$

With the second subgroup, the left cosets are the same as the right cosets. That's not the case with the first subgroup.

= Problem 2: $g^k$ has order $n slash gcd(n,k)$
Do Exercise 2.26 on p. 58.

Let $G$ be a group and let $g in G$ be an element of order $n$, and let $k >= 1$.

== (a)

#lemma[
  If $g$ has order $n$ then $g^j = e$ iff $n$ divides $j$.
]
#proof[
  By the division algorithm,
  $
    j = q n + r
  $
  for some integer $q$ and $0 <= r < n$.

  Raising $g$ to both sides,
  $
    g^j = (g^n)^q g^r
  $
  which simplifies to
  $
    g^r = e
  $
  since $g^j = g^n = e$.

  But then $r$ must be zero since $n$ is the _smallest_ positive integer such that $g^n = e$. So $n$ divides $j$.

  Now suppose that $n divides j$. Then $j = n q$ for some integer $q$, and
  $
    g^j = (g^n)^q = e.
  $
]

#theorem[
  $g^k$ has order $n slash gcd(n,k)$.
]
#proof[
  Let
  $
    m = gcd(n,k)
  $
  and let $x$ be the order of $g^k$.

  Then
  $
    (g^k)^(n slash m) = (g^n)^(k slash m) = e
  $
  since $g^n = e$ and $k slash m$ is an integer. So $x divides n slash m$ by the lemma above.

  Now,
  $
    (g^k)^x = e
  $
  so $n divides k x$. By Bezout's identity, there exist integers $a,b$ such that
  $
    a n + b k = m .
  $
  Multiply both sides by $x$ to get
  $
    a n x + b k x = m x .
  $

  Since $n divides k x$ and of course $n divides a n x$, we have $n divides m x$. So
  $
    m x = n q
  $
  for some integer $q$, so
  $
    x = q (n slash m) .
  $

  That is, $n slash m divides x$. Since both divide the other, $x = n slash m$ as desired.
 ]

== (b)

#theorem[
  If $G = gen(g)$ is a cyclic group of order $n$, then $g^k$ generates $G$ iff $gcd(n,k) = 1$.
]
#proof[
  Suppose that $g^k$ generates all of $G$. Then the order of $g^k$ must be $n$. But by the previous part, the order of $g^k$ is $n slash gcd(n,k)$. So
  $
    n/gcd(n,k) = n,
  $
  i.e.,
  $
    gcd(n,k) = 1.
  $

  In the other direction suppose that $gcd(n,k) = 1$. Then the order of $g^k$ is $n slash gcd(n,k) = n$. That is, the size of the group $gen(g^k)$ is $n$. But $gen(g^k)$ is a subgroup of $G$, so $gen(g^k)$ must be all of $G$.
]


= Problem 3: Characterizing all subgroups of cyclic groups
Do Exercise 2.27 on p. 58.

Let $G$ be a cyclic group of order $n$, and let $d >= 1$ be an integer.

== (a)

#theorem[
  Every subgroup of $G$ is cyclic.
]
#proof[
  Let $H$ be a subgroup of $G$. If $H = G$ then it's cyclic. If $H$ consists of just the identity then it's also cyclic and we're done.

  Let $g$ be a generator of $G$ and let $H$ be some nontrivial subgroup of $G$ and let $m$ be the smallest positive integer such that
  $
    g^m in H .
  $
  Then since $H$ is closed under the group law and contains identity and inverses,
  $
    gen(g^m) subset.eq H .
  $

  Let $g^j in H$ but $g^j in.not gen(g^m)$. By the division algorithm,
  $
    j = m q + r
  $
  with $q in ZZ$ and $0 < r < m$. Raising $g$ to both sides,
  $
    g^j = (g^m)^q g^r
  $
  so
  $
    g^r = g^j (g^m)^(-q) .
  $
  Since both $g^j in H$ and $gen(g^m) subset.eq H$, and $H$ is closed under the group operation, we must have $g^r in H$. But this contradicts that $m$ is the _smallest_ positive integer with $g^m in H$. So no such $g^j in H$ can exist, and we have $H = gen(g^m)$.
]

== (b)

#theorem[
  If $d divides n$ then $G$ has a unique subgroup of order $d$.
]
#proof[
  Let $m = n slash d$, where $m$ is an integer since $d divides n$. Then
  $
    gcd(n,m) = m
  $
  because $m divides n$.

  Then by Problem 2 part a, $gen(g^m)$ has order $n slash gcd(n,m) = n slash m = d$. So $gen(g^m)$ is a subgroup of order $d$.

  Let $H$ be some subgroup of order $d$. By the previous part, $H = gen(g^k)$ for some $k$. Then, since $g^k$ has order $n slash gcd(n,k)$, we have
  $
    n/gcd(n,k) = d
  $
  so
  $
    gcd(n,k) = n / d = m 
  $
  so
  $
    m divides k .
  $
  But then $g^k = (g^m)^q$ for some integer $q$, so $gen(g^k) subset.eq gen(g^m)$. Since both of these are finite with order $d$, we must have
  $
    gen(g^k) = gen(g^m),
  $
  i.e., the subgroup is unique.
]

== (c)
#theorem[
  If $d$ does not divide $n$ then $G$ does not have a subgroup of order $d$.
]
#proof[
  Let $H$ be a subgroup of order $d$. By Lagrange's Theorem, the order of $H$ divides the order of $G$, contradicting that $d$ does not divide $n$.
]

= Problem 4: When two elements of $G$ determine the same coset of $H$
Do Exercise 2.37 on p. 60.

#theorem[
  Let $G$ be a group, let $H$ be a subgroup of $G$, and let $g_1,g_2 in G$. Then the following statements are equivalent:
  1. $g_1 H = g_2 H$
  2. There is an element $h in H$ such that $g_1 = g_2 h$.
  3. $g_2^(-1) g_1 in H$
]
#proof[
  ($(1) <=> (2)$)

  Suppose $g_1 H = g_2 H$. Since $H$ is a subgroup, $e in H$. So the set $g_1 H$ contains $g_1 e = g_1$. So $g_1 in g_2 H$. Every element in $g_2 H$ is of the form $g_2 h$ for some $h in H$, so $g_1 = g_2 h$ for some $h in H$.

  Conversely, suppose that $g_1 = g_2 h$ for some $h in H$. Then the set
  $
    g_1 H = (g_2 h) H = g_2 (h H)
  $
  by associativity.

  Now, $h H subset.eq H$ since $H$ is a subgroup and therefore closed under the group operation. And since $h^(-1) in H$, every element $h' in H$ can be written as $h (h^(-1) h') in h H$, so $H subset.eq h H$.

  So $h H = H$ and 
  $
    g_1 H = g_2 H .
  $

  ($(2) <=> (3)$)

  Suppose there is an element $h in H$ such that
  $
    g_1 = g_2 h .
  $
  Multiplying on the left by $g_2^(-1)$, we get that
  $
    g_2^(-1) g_1 = h in H .
  $

  Conversely, suppose that
  $
    g_2^(-1) g_1 in H .
  $
  Let
  $
    h = g_2^(-1) g_1,
  $
  where $h in H$ by hypothesis.

  Multiplying on the left by $g_2$, we get that
  $
    g_1 = g_2 h .
  $
]

= Problem 5: Index Multiplication Rule
Do Exercise 2.39 on p. 60. 

Let $G$ be a group, and let $K subset.eq H subset.eq G$ be subgroups. The index of a subgroup is its number of distinct cosets.

#theorem[
  Let $G$ be finite. Then
  $
    (G:K) = (G:H)(H:K) .
  $
]
#proof[
  By Lagrange's Theorem,
  $
    \#G = (G:H) \#H \
    "and"\
    \#H = (H:K) \#K \
  $
  so, by substitution,
  $
    \#G = (G:H)(H:K) \#K .
  $
  Since $\#K$ is finite and nonzero (a group has at least one member),
  $
    (\#G)/(\#K) = (G:H)(H:K) .
  $

  Applying Lagrange's Theorem to $G$ and $K$, we get
  $
    (\#G)/(\#K) = (G:K)
  $
  and the result follows.
]

= Problem 6: Products and homomorphisms
Do Exercise 2.45 on pp. 61-62. [You can skip the "bonus".]

Let $G_1$ and $G_2$ be groups, and let $p_1,p_2, iota_1, iota_2$ be the projection and inclusion maps described in the book.

== (a)

Suppose $G$ is some other group and we are given group homomorphisms
$
  psi_1: G -> G_1 quad "and" quad psi_2: G -> G_2 .
$

#theorem[
  There exists a unique group homomorphism
  $
    phi: G -> G_1 times G_2
  $
  with the property that
  $
    p_1(phi(g)) = psi_1(g) quad "and" quad p_2(phi(g)) = psi_2(g)
  $
  for all $g in G$.
]
#proof[
  Define $phi: G -> G_1 times G_2$ by
  $
    phi(g) = (psi_1(g), psi_2(g)) .
  $

  Then $phi$ is a group homomorphism, since
  $
    phi(g h) = (psi_1(g h), psi_2(g h)) = (psi_1(g), psi_2(g)) (psi_1(h), psi_2(h))= phi(g) phi(h),
  $
  because $psi_1$ and $psi_2$ are homomorphisms, and the group law on $G_1 times G_2$ is component-wise.

  We also have that
  $
    p_1(phi(g)) = psi_1(g) quad "and" quad p_2(phi(g)) = psi_2(g)
  $
  just by definition.

  Suppose some other homomorphism $theta$ also has the property above. Then for any element $g in G$, the coordinates of $theta(g)$ are completely determined to be
  $
    theta(g) = (psi_1(g), psi_2(g)),
  $
  i.e., $theta(g) = phi(g)$. So $phi$ is unique.
]

== (b)

#theorem[
  Suppose that $G$ is an abelian group, and suppose we are given group homomorphisms
  $
    lambda_1: G_1 -> G quad "and" quad lambda_2: G_2 -> G.
  $
  Then there is a unique group homomorphism
  $
    mu: G_1 times G_2 -> G
  $
  with the property that for all $g_1 in G_1$ and all $g_2 in G_2$ we have
  $
    mu(iota_1(g_1)) = lambda_1(g_1) quad "and" quad mu(iota_2(g_2)) = lambda_2(g_2).
  $
]
#proof[
  Define $mu: G_1 times G_2 -> G$ as
  $
    mu(g_1,g_2) = lambda_1(g_1) lambda_2(g_2) .
  $

  Then $mu$ has the property above, since
  $
    mu(iota_1(g_1)) = mu(g_1,e) = lambda_1(g_1) dot e = lambda_1(g_1)
  $
  since $lambda_2(e) = e$ because $lambda_2$ is a group homomorphism. Similarly,
  $
    mu(iota_2(g_2)) = lambda_2(g_2).
  $

  To see that $mu$ is a homomorphism, we compute
  $
    mu((g_1,g_2) dot (h_1,h_2)) \
    &= mu(g_1 h_1, g_2 h_2) \
    &= lambda_1(g_1 h_1) lambda_2(g_2 h_2) \
    &= lambda_1(g_1) lambda_1(h_1) lambda_2(g_2) lambda_2(h_2) \
    &= lambda_1(g_1) lambda_2(g_2) lambda_1(h_1) lambda_2(h_2) quad "since" G "is abelian" \
    &= mu(g_1,g_2) mu(h_1,h_2) .
  $

  Suppose some other homomorphism $nu: G_1 times G_2 -> G$ has the property that 
  $
    nu(iota_1(g_1)) = lambda_1(g_1) quad "and" quad nu(iota_2(g_2)) = lambda_2(g_2).
  $

  We may write any element of $G_1 times G_2$ as
  $
    (g_1, g_2) = (g_1,e) dot (e,g_2) = iota_1(g_1) dot iota_2(g_2) .
  $

  Then
  $
    nu(g_1,g_2) = nu(iota_1(g_1) dot iota_2(g_2)) = nu(iota_1(g_1)) dot nu(iota_2(g_2)) = lambda_1(g_1) dot lambda_2(g_2) = mu(g_1, g_2) .
  $
  Hence $mu$ is unique.
]

== (c)

#theorem[
  Let $Gamma$ be a non-abelian group, let
  $
    G_1 = G_2 = G = Gamma,
  $
  and let
  $
    lambda_1: G_1 -> G quad "and" quad lambda_2: G_2 -> G
  $
  both be the identity map.

  Then there is no homomorphism $mu$ satisfying
  $
    mu(iota_1(g_1)) = lambda_1(g_1) quad "and" quad mu(iota_2(g_2)) = lambda_2(g_2).
  $
]
#proof[
  Suppose there's a homomorphism
  $
    mu: Gamma times Gamma -> Gamma
  $
  with
  $
    mu(a,e) = a quad "and" quad mu(e,b) = b.
  $

  By the argument in part (b) (which didn't use that $G$ is abelian), if such a homomorphism exists, we must have
  $
    mu(a,b) = a b .
  $

  Since $Gamma$ is non-abelian there must exist some $x,y in Gamma$ such that $x y != y x$.

  But then
  $
    mu((e,y)(x,e)) = mu(x,y) = x y != y x = mu(e,y) mu(x,e),
  $
  so $mu$ is not a homomorphism.
]
