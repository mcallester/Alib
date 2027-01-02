
/** ========================================================================
Algbra requires functions
========================================================================**/

declare_package(`algebra);

clear_event(start_algebra); 

define start_algebra true; 

/** ========================================================================
group definition
========================================================================**/
break_on_user_error[0]=1;

define magma(s:type){class(){op:s=>s=>s}};

define semigroup(s:type){class (magma(s)){is(op,associative)}};

theorem check_associativity(s:type; SG:semigroup(s)){is(SG.op,associative)};

define group(s:type){class (semigroup(s)){
  id:s;
  forall(x:s){op(id,x) = x && op(x,id) = x};
  inv:s=>s;
  forall(x:s){op(inv(x),x) = id && op(x,inv(x)) = id}}};

theorem group_check_associativity(s:type; G:group(s)){is(G.op,associative)};

define test (s:type;G:group(s)){is(G,group)};
