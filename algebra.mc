
/** ========================================================================
Algbra requires functions
========================================================================**/

declare_package(`algebra);
/***  {42;done}***/

clear_event(start_algebra); 
/***  after 23 id_is_a_perm;***/

define start_algebra true; 
/***  event 24 max_exps 0 net_exps 0 rules 0***/

/** ========================================================================
group definition
========================================================================**/
break_on_user_error[0]=1;
/***  {43;done}***/

define magma(s:type){class(){op:s=>s=>s}};
/***  event 25 max_exps 62 net_exps 57 rules 422***/

define semigroup(s:type){class (magma(s)){is(op,associative)}};
/***  event 26 max_exps 967 net_exps 967 rules 1861***/

define group(s:type){class (semigroup(s)){
  id:s;
  forall(x:s){op(id,x) = x && op(x,id) = x};
  inv:s=>s;
  forall(x:s){op(inv(x),x) = id && op(x,inv(x)) = id}}};
/***  event 27 max_exps 3523 net_exps 1890 rules 21455***/

define test (s:type;G:group(s)){is(G,group)};
/***  event 28 max_exps 346 net_exps 211 rules 4010***/

