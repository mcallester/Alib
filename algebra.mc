
/** ========================================================================
Algbra requires functions
========================================================================**/

declare_package(`algebra);
/***  {42;done}***/

clear_event(start_algebra); 
/***  after 29 restrict_domain2;***/

define start_algebra true; 
/***  event 30 max_exps 0 net_exps 0 rules 0***/

/** ========================================================================
group definition
========================================================================**/
break_on_user_error[0]=1;
/***  {43;done}***/

define magma(s:type){class(){op:s=>s=>s}};
/***  event 31 max_exps 86 net_exps 81 rules 1055***/

define semigroup(s:type){class (magma(s)){is(op,associative)}};
/***  event 32 max_exps 1019 net_exps 1019 rules 2507***/

theorem check_associativity(s:type; SG:semigroup(s)){is(SG.op,associative)};
/***  event 33 max_exps 25120 net_exps 25120 rules 97832***/

define group(s:type){class (semigroup(s)){
  id:s;
  forall(x:s){op(id,x) = x && op(x,id) = x};
  inv:s=>s;
  forall(x:s){op(inv(x),x) = id && op(x,inv(x)) = id}}};
/***  event 34 max_exps 8597 net_exps 1504 rules 122301***/

theorem group_check_associativity(s:type; G:group(s)){is(G.op,associative)};
/***  event 35 max_exps 7209 net_exps 7199 rules 48204***/

define test (s:type;G:group(s)){is(G,group)};
/***  event 36 max_exps 4974 net_exps 215 rules 29753***/

