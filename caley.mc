
/** ========================================================================
requires functions and algebra
========================================================================**/

declare_package(`caley);
/***  {44;done}***/

clear_event(start_caley); /** the event start_caley is not present **/
/***  after 28 test;***/

define start_caley true; /** event 22 max 0 net 0 **/
/***  event 29 max_exps 0 net_exps 0 rules 0***/

/** ========================================================================
The caley group
========================================================================**/

//theorem caley_left_identity (s:type; G:group(s); x:permutation(s)){perm_composition(id_fun(s),x) = x};
//theorem caley_right_identity (s:type; G:group(s); x:permutation(s)){perm_composition(x,id_fun(s)) = x};
//theorem caley_left_inverse (s:type; G:group(s); x:permutation(s)){perm_composition(bij_inverse(x),x) = id_fun(s)};
//theorem caley_right_inverse (s:type; G:group(s); x:permutation(s)){id_fun(s) = perm_composition(x,bij_inverse(x))};
//theorem caley_perm_associative (s:type){is(perm_composition(s),associative(permutation(s)))};

define caley_group(s:type; G:group(s)){
  obj(group(permutation(s))){
    op = perm_composition;
    id = id_fun(s);
    inv = bij_inverse}
  };
/***  event 30 max_exps 6740 net_exps 5781 rules 31791***/





Group:type->type

G:group(s)

f:G.member -> permutation(G.member)

Carry(Group,f)(G.op) = Caley(G).op


