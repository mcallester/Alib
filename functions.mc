
initialize();

/** ========================================================================
functions starts form initialization
========================================================================**/

declare_package(`functions);

clear_event(start_functions);
/***  after 0 initialization;***/

proof_stepping[0] = 0;
/***  {42;done}***/

break_on_user_error[0] = 1;
/***  {43;done}***/

define start_functions true;
/***  event 1 max_exps 0 net_exps 0 rules 0***/

where();
/***  {after 1 start_functions;}***/

exp_limit[0] = 100000;
/***  {44;done}***/

/** ========================================================================

========================================================================**/

define id_fun(sigma:type){lambda(x:sigma){x}};
/***  event 2 max_exps 113 net_exps 112 rules 418***/

define preimage(sigma:type;tau:type;y:tau; f:sigma=>tau){x:sigma:f(x)=y};
/***  event 3 max_exps 2800 net_exps 2800 rules 8096***/

define injection(tau:type;sigma:type){
  assert(f:tau=>sigma){
    forall(y:sigma){
      unique(preimage(y,f))}}};
/***  event 4 max_exps 671 net_exps 671 rules 2967***/

define surjection(tau:type;sigma:type){
  assert(f:tau=>sigma){
    forall(y:sigma){
      inhabited(preimage(y,f))}}};
/***  event 5 max_exps 257 net_exps 234 rules 1570***/

define bijection(tau:type;sigma:type){
  assert(f:tau=>sigma){is(f,injection) && is(f,surjection)}};
/***  event 6 max_exps 409 net_exps 409 rules 2537***/

clear_event(bijections_invert);
/***  after 6 bijection;***/

theorem bijections_invert(tau:type;sigma:type;f:bijection(sigma,tau)){
  exists(g:tau=>sigma){forall(x:sigma){g(f(x))=x}}
  }{
  witness(lambda(y:tau){the(x:sigma){f(x)=y}})};
/***  {non-break error (likely a segment fault) --- to resume type p NIDE()}***/

[lambda(x:tau){
    the(assert(x_2:sigma){equal(f(x_2),x)})}([gvar:tau#0])
  @range([lambda(x:tau){
             the(assert(x_2:sigma){equal(f(x_2),x)})}@arrow(tau,
                                                            range(lambda(x:tau){
                                                                    the(assert(x_2:sigma){equal(f(x_2),x)})}))#0])#0]

[lambda(x:tau){
    the(assert(x_2:sigma){equal(f(x_2),x)})}([gvar:tau#0])
  @range([lambda(x:tau){
             the(assert(x_2:sigma){equal(f(x_2),x)})}
           @arrow(tau,
                  range([lambda(x:tau){
                            the(assert(x_2:sigma){equal(f(x_2),x)})}@arrow(tau,
                                                                           range(lambda(x:tau){
                                                                                   the(assert(x_2:sigma){equal(f(x_2),x)})}))#0]))#0])#0]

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


define bij_inverse(
		   tau:type;
		   sigma:type;
		   f:bijection(sigma,tau)){
  the(g:tau=>sigma){forall(x:sigma){g(f(x))=x}}};

theorem bij_inverse_implementation(
				   tau:type;
				   sigma:type;
				   f:bijection(sigma,tau);
				   g1 =def lambda(y:tau){the(preimage(y,f))};
				   g2 =def bij_inverse(f)){
  g1 = g2};

theorem bij_inverse_thm1(
			 tau:type;
			 sigma:type;
			 f:bijection(sigma,tau);
			 g =def bij_inverse(f)){
  is(g,bijection)
  }{
  show(x:sigma){inhabited(preimage(x,g))}{witness(f(x))};
  show(x:sigma;y:preimage(x,g)){y=f(x)};};

define composition(
		   sigma:type;
		   tau:type;
		   gamma:type;
		   f:tau=>gamma;
		   g:sigma=>tau){
  lambda(x:sigma){f(g(x))}};

theorem bij_inverse_thm2 (
			  s:type;
			  u:type;
			  f:bijection(s,u)){
  composition(bij_inverse(f),f) = id_fun(s) && composition(f,bij_inverse(f)) = id_fun(u)};

clear_event(bij_composition_thm);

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

clear_event(permutation);
define permutation(sigma:type){bijection(sigma,sigma)};

clear_event(permutation_thm1);
theorem permutation_thm1 (
			  s:type;
			  f:permutation(s);
			  g:permutation(s)){
  is(composition(f,g),permutation(s))};




theorem permutation_thm2(
			 s:type;
			 f:permutation(s)){
  composition(f,bij_inverse(f)) = id_fun(s)};

define associative(s:type){
  assert(f:s=>s=>s){
    forall(x:s;y:s;z:s){
      f(x,f(y,z))=f(f(x,y),z)}}};

define perm_composition(
			s:type;
			f:permutation(s);
			g:permutation(s)){
  composition(s,s,s,f,g)};//{lambda(x:s){f(g(x))}};

theorem composition_of_perms(s:type; p1:permutation(s); p2:permutation(s)){is(perm_composition(p1,p2), permutation(s))};

clear_event(composition_of_perms2);

theorem composition_of_perms2(
			      s:type;
			      p:permutation(s);
			      f =def perm_composition(p)){
  is(f, permutation(s)=>permutation(s))};

theorem composition_assoc_perms(s:type){is(perm_composition(s), associative(permutation(s)))}{ /*  */
  using(op =def perm_composition(s)){
    show(px:permutation(s);
         py:permutation(s);
         pz:permutation(s)){op(px,op(py,pz)) = op(op(px,py),pz)}}};

clear_event(id_is_a_perm);

theorem id_is_a_perm(
                     s:type){
  is(id_fun(s), permutation(s))}{
  show(x:s;
       pre1:preimage(x,id_fun(s));
       pre2:preimage(x,id_fun(s))){pre1=pre2}
  };

define range(s:type; u:type; f:s=>u){assert(x:u){inhabited(preimage(x,f))}};

theorem empty_domain(s:type; u:type; v:subtype(u); f:s=>u; not(inhabited(s))){is(f,s=>v)};

theorem restrict_to_range(s:type; u:type; f:s=>u){is(f,s=>range(f))}{
  show(x:s){is(f(x),range(f))}};

theorem inj_restrict_to_bij(s:type; u:type; f:injection(s,u)){is(f, bijection(s,range(f)))}{
  show{is(f,injection(s,range(f)))}{
    show(y:range(f)){unique(preimage(y,f))}};
  show{is(f,surjection(s,range(f)))}{
    show(y:range(f)){inhabited(preimage(y,f))}}};

define restrict_domain(s:type; u:type; f:arrow(s,u); dom:subtype(s)){
  lambda(x:dom){f(x)}};

define restrict_domain2(s:type; u:type; v:type; f:arrow(s,arrow(u,v)); dom1:subtype(s); dom2:subtype(u)){
  lambda(x:dom1; y:dom2){f(x,y)}};


