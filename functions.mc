
initialize();
/***  {37;done}***/

/** ========================================================================
functions starts form initialization
========================================================================**/

declare_package(`functions);
/***  {38;done}***/

clear_event(start_functions);
/***  after 0 initialization;***/

proof_stepping[0] = 0;
/***  {39;done}***/

break_on_user_error[0] = 1;
/***  {40;done}***/

define start_functions true;
/***  event 1 max_exps 0 net_exps 0 rules 0***/

where();
/***  {after 1 start_functions;}***/

exp_limit[0] = 100000;
/***  {41;done}***/

/** ========================================================================

========================================================================**/

define id_fun(sigma:type){lambda(x:sigma){x}};
/***  event 2 max_exps 96 net_exps 96 rules 254***/

define preimage(sigma:type;tau:type;y:tau; f:sigma=>tau){x:sigma:f(x)=y};
/***  event 3 max_exps 2705 net_exps 2705 rules 6633***/

define injection(tau:type;sigma:type){
  assert(f:tau=>sigma){
    forall(y:sigma){
      unique(preimage(y,f))}}};
/***  event 4 max_exps 671 net_exps 671 rules 2597***/

define surjection(tau:type;sigma:type){
  assert(f:tau=>sigma){
    forall(y:sigma){
      inhabited(preimage(y,f))}}};
/***  event 5 max_exps 257 net_exps 234 rules 1267***/

define bijection(tau:type;sigma:type){
  assert(f:tau=>sigma){is(f,injection) && is(f,surjection)}};
/***  event 6 max_exps 409 net_exps 409 rules 2072***/

clear_event(bijections_invert);
/***  after 6 bijection;***/

theorem bijections_invert(tau:type;sigma:type;f:bijection(sigma,tau)){
  exists(g:tau=>sigma){forall(x:sigma){g(f(x))=x}}
  }{
  witness(lambda(y:tau){the(x:sigma){f(x)=y}})};
/***  event 7 max_exps 1960 net_exps 1960 rules 7757***/


theorem bij_inverses_unique (tau:type; sigma:type; f:bijection(sigma,tau)){
  unique(g:tau=>sigma : forall(x:sigma){g(f(x))=x})
  }{
  show(
       g1:tau=>sigma: forall(x:sigma){g1(f(x))=x};
       g2:tau=>sigma:forall(x:sigma){g2(f(x))=x}){
    g1 = g2
    }{
    show(y:tau){g1(y)=g2(y)}{
      using(x:sigma:y=f(x))}}
  };
/***  event 8 max_exps 1536 net_exps 139 rules 12869***/


define bij_inverse(
		   tau:type;
		   sigma:type;
		   f:bijection(sigma,tau)){
  the(g:tau=>sigma){forall(x:sigma){g(f(x))=x}}};
/***  event 9 max_exps 1261 net_exps 1261 rules 5204***/

theorem bij_inverse_implementation(
				   tau:type;
				   sigma:type;
				   f:bijection(sigma,tau);
				   g1 =def lambda(y:tau){the(preimage(y,f))};
				   g2 =def bij_inverse(f)){
  g1 = g2};
/***  event 10 max_exps 3428 net_exps 2948 rules 27963***/

clear_event(bij_inverse_thm1);
/***  after 10 bij_inverse_implementation;***/

theorem bij_inverse_thm1(
                         tau:type;
                         sigma:type;
                         f:bijection(sigma,tau);
                         g =def bij_inverse(f)){
  is(g,bijection)
  }{
  //show(x:sigma){inhabited(preimage(x,g))}{witness(f(x))};
  //show(x:sigma;y:preimage(x,g)){y=f(x)}
  };
/***  event 11 max_exps 688 net_exps 117 rules 8109***/

define composition(
		   sigma:type;
		   tau:type;
		   gamma:type;
		   f:tau=>gamma;
		   g:sigma=>tau){
  lambda(x:sigma){f(g(x))}};
/***  event 12 max_exps 28803 net_exps 28803 rules 81141***/

theorem bij_inverse_thm2 (
			  s:type;
			  u:type;
			  f:bijection(s,u)){
  composition(bij_inverse(f),f) = id_fun(s) && composition(f,bij_inverse(f)) = id_fun(u)};
/***  event 13 max_exps 13529 net_exps 13529 rules 26997***/

clear_event(bij_composition_thm);
/***  after 13 bij_inverse_thm2;***/

theorem bij_composition_thm (
			     s:type;
			     u:type;
			     v:type;
			     f:bijection(u,s);			     
			     g:bijection(v,u);
			     h =def composition(f,g)){
  is(h,bijection)}{
  show(xs:s){inhabited(preimage(xs,h))}{
    using(xu:preimage(xs,f);xv:preimage(xu,g))};
  
  show(xs:s){unique(preimage(xs,h))}{
    show(zv1:preimage(xs,h);
         zv2:preimage(xs,h)){zv1=zv2}{
      using(name1 =def g(zv1); name2 =def g(zv2))
      }}};
/***  event 14 max_exps 66811 net_exps 66811 rules 222543***/

clear_event(permutation);
/***  after 14 bij_composition_thm;***/
define permutation(sigma:type){bijection(sigma,sigma)};
/***  event 15 max_exps 438 net_exps 438 rules 1079***/

clear_event(permutation_thm1);
/***  after 15 permutation;***/
theorem permutation_thm1 (
			  s:type;
			  f:permutation(s);
			  g:permutation(s)){
  is(composition(f,g),permutation(s))};
/***  event 16 max_exps 11204 net_exps 11204 rules 35880***/




theorem permutation_thm2(
			 s:type;
			 f:permutation(s)){
  composition(f,bij_inverse(f)) = id_fun(s)};
/***  event 17 max_exps 4123 net_exps 3612 rules 16145***/

define associative(s:type){
  assert(f:s=>s=>s){
    forall(x:s;y:s;z:s){
      f(x,f(y,z))=f(f(x,y),z)}}};
/***  event 18 max_exps 4579 net_exps 964 rules 12331***/

define perm_composition(
			s:type;
			f:permutation(s);
			g:permutation(s)){
  composition(s,s,s,f,g)};//{lambda(x:s){f(g(x))}};
/***  event 19 max_exps 1882 net_exps 377 rules 19246***/

theorem composition_of_perms(s:type; p1:permutation(s); p2:permutation(s)){is(perm_composition(p1,p2), permutation(s))};
/***  event 20 max_exps 5591 net_exps 5591 rules 43017***/

clear_event(composition_of_perms2);
/***  after 20 composition_of_perms;***/

theorem composition_of_perms2(
			      s:type;
			      p:permutation(s);
			      f =def perm_composition(p)){
  is(f, permutation(s)=>permutation(s))};
/***  event 21 max_exps 1349 net_exps 120 rules 11302***/

theorem composition_assoc_perms(s:type){is(perm_composition(s), associative(permutation(s)))}{ /*  */
  /* using(op =def perm_composition(s)){ */
  /*   show(px:permutation(s); */
  /*        py:permutation(s); */
  /*        pz:permutation(s)){op(px,op(py,pz)) = op(op(px,py),pz)}} */
  };
/***  event 22 max_exps 5732 net_exps 5732 rules 10142***/

clear_event(id_is_a_perm);
/***  after 22 composition_assoc_perms;***/

theorem id_is_a_perm(
                     s:type){
  is(id_fun(s), permutation(s))}{
  show(x:s;
       pre1:preimage(x,id_fun(s));
       pre2:preimage(x,id_fun(s))){pre1=pre2}
  };
/***  event 23 max_exps 11402 net_exps 10826 rules 257050***/

define range(s:type; u:type; f:s=>u){assert(x:u){inhabited(preimage(x,f))}};
/***  event 24 max_exps 1657 net_exps 1657 rules 11145***/

theorem empty_domain(s:type; u:type; v:arrow(u,bool); f:s=>u; not(inhabited(s))){is(f,s=>assert(x:u){v(x)})};
/***  event 25 max_exps 1350 net_exps 1350 rules 21559***/

theorem restrict_to_range(s:type; u:type; f:s=>u; range_f =def assert(x:u){exists(y:s){x=f(y)}}){is(f,s=>range_f)}{
  show(y:s){is(f(y),range_f)}};
/***  event 26 max_exps 2617 net_exps 2617 rules 40810***/

theorem inj_restrict_to_bij(s:type; u:type; f:injection(s,u); range_f =def assert(x:u){exists(y:s){x=f(y)}}){is(f, bijection(s,range_f))}{
  /* show{is(f,injection(s,range(f)))}{ */
  /*   show(y:range(f)){unique(preimage(y,f))}}; */
  /* show{is(f,surjection(s,range(f)))}{ */
  /*   show(y:range(f)){inhabited(preimage(y,f))}} */
  };
/***  event 27 max_exps 14686 net_exps 14686 rules 50320***/

define restrict_domain(s:type; u:type; f:arrow(s,u); dom:arrow(s,bool)){
  lambda(x:assert(xx:s){dom(xx)}){f(x)}};
/***  event 28 max_exps 4718 net_exps 4718 rules 44293***/

define restrict_domain2(s:type; u:type; v:type; f:arrow(s,arrow(u,v)); dom1:arrow(s,bool); dom2:arrow(u,bool)){
  lambda(x:assert(xx:s){dom1(xx)}; y:assert(yy:u){dom2(yy)}){f(x,y)}};
/***  event 29 max_exps 57435 net_exps 57435 rules 235447***/
