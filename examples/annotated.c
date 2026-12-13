void sum(unsigned n) {
  unsigned i=0, s=0;
  while (i<n)
    __CPROVER_assigns(i,s)
    __CPROVER_loop_invariant(i<=n && s==3u*i)
    __CPROVER_decreases(n-i)
  { i++; s+=3; }
  __CPROVER_assert(s==3u*n, "sum");
}
