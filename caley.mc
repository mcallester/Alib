
/** ========================================================================
requires functions and algebra
========================================================================**/

declare_package(`caley);
/***  {44;done}***/

clear_event(start_caley); /** the event start_caley is not present **/
/***  after 36 test;***/

define start_caley true; /** event 22 max 0 net 0 **/
/***  event 37 max_exps 0 net_exps 0 rules 0***/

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
/***  event 38 max_exps 14580 net_exps 3874 rules 92595***/

theorem test1(s:type; G:group(s)){is(G.op,associative(s))};
/***  event 39 max_exps 4955 net_exps 0 rules 28019***/

define left_multiplication_map_x(s:type; G:group(s); x:s; input:s){
  G.op(x,input)};
/***  event 40 max_exps 5151 net_exps 747 rules 50678***/



clear_event(left_multiplication_map_isa_permutation);
/***  after 40 left_multiplication_map_x;***/
proof_stepping[0]=0;
/***  {45;done}***/

theorem left_multiplication_map_isa_permutation(s:type; G:group(s); x:s; lx =def left_multiplication_map_x(G,x)){is(lx,permutation(s))}{
  using(focus =def G.inv(x)){
    show{is(lx,injection(s,s))}{
      show(y:s){unique(preimage(y,lx))} {
        using(pre =def G.op(G.inv(x),y)){
          show(other_pre:preimage(y,lx)){other_pre = pre}}}};
    show{is(lx,surjection(s,s))} {
      show(y:s){inhabited(preimage(y,lx))}{
        //        using(pre =def G.op(G.inv(x),y))
        }}}};
/***  {dynamic-check error}***/

net_rule_counts()
/***  {
    46;
    {
      apply_arrow_type:8645387;
      assert_truth_internal1:4792929;
      accumulate_types2:477981;
      accumulate_types1:138463;
      accumulate_types10:132123;
      safety_noticer_lambda1:110267;
      show_core1:83740;
      notice_safety_universetype:81236;
      assert_equal_internal1:70578;
      expsubst1:65405;
      compute_expsubst1:47198;
      accumulate_types6:31663;
      truth_noticer_inhabited1:30487;
      truth_noticer_unique1:30283;
      safety_noticer_pi1:27841;
      safety_noticer_lambda2:15582;
      accumulate_types7:15022;
      normal_form_step1:13765;
      truth_noticer_is1:10092;
      safety_noticer_conservative1:4642;
      truth_noticer_implies4:3273;
      truth_noticer_implies6:3273;
      safety_noticer_forall1:1756;
      safety_noticer_forall2:1756;
      truth_noticer_unique2:1312;
      truth_noticer_and2:1146;
      safety_noticer_id_1:605;
      truth_noticer_implies3:396;
      safety_noticer_and1:382;
      top_down_safety_and1:382;
      safety_noticer_and3:381;
      empty_domain:198;
      safety_noticer_pi2:89;
      safety_noticer_subtype:58;
      safety_noticer_the2:36;
      congruence_check1:9;
      negation1:7;
      show_noticer_unique1:4;
      show_noticer_and1:2;
      accumulate_types5:1;}}***/

//left_multiplication_map_x(s,G,some x:s)

clear_event(left_multiplication_map);
/***  after 41 left_multiplication_map_isa_permutation;***/

define left_multiplication_map(s:type; G:group(s)){assert(lx:permutation(s)){exists(x:s){lx = left_multiplication_map_x(s,G,x)}}};
/***  event 42 max_exps 6759 net_exps 1139 rules 88830***/

theorem left_map_membership(s:type; G:group(s); x:s){is(left_multiplication_map_x(G,x),left_multiplication_map(G))};
/***  event 43 max_exps 6883 net_exps 333 rules 103480***/

theorem left_map_is_permutation(s:type; G:group(s)){every(left_multiplication_map(G),permutation(s))};
/***  event 44 max_exps 5623 net_exps 58 rules 51574***/

theorem left_map_seed(s:type; G:group(s); lx:left_multiplication_map(G); possible_seeds =def assert(x:s){lx = left_multiplication_map_x(G,x)}){
  unique(possible_seeds) && inhabited(possible_seeds)
  }{
  show(x1:possible_seeds; x2:possible_seeds){x1=x2}};
/***  event 45 max_exps 14543 net_exps 1409 rules 286970***/

theorem left_map_subtype_permutation(s:type; G:group(s)){is(left_multiplication_map(G),subtype(permutation(s)))};
/***  event 46 max_exps 5628 net_exps 113 rules 52034***/

theorem composition_of_left_mults(s:type; 
                                  G:group(s); 
                                  p1:left_multiplication_map(G); 
                                  p2:left_multiplication_map(G)){
  is(perm_composition(p1,p2), left_multiplication_map(G))}{
  using(x1:s:p1=left_multiplication_map_x(s,G,x1);
        x2:s:p2=left_multiplication_map_x(s,G,x2);
        xnew =def G.op(x1,x2))};
/***  event 47 max_exps 53440 net_exps 11405 rules 699715***/

exp_limit[0] = 250000;
/***  {46;done}***/

define perm_composition_lefts(s:type; G:group(s)){
  restrict_domain2(permutation(s), permutation(s), permutation(s), perm_composition(s), left_multiplication_map(G), left_multiplication_map(G))
  };
/***  event 48 max_exps 239143 net_exps 239143 rules 1012671***/

theorem composition_of_left_mults_arrow(s:type; G:group(s)){
  is(perm_composition_lefts(G),
     arrow(left_multiplication_map(G),
           arrow(left_multiplication_map(G), left_multiplication_map(G))))
  };
/***  event 49 max_exps 5752 net_exps 156 rules 62018***/

theorem composition_of_left_mults_associative(s:type; G:group(s)){
  is(perm_composition_lefts(G), associative(left_multiplication_map(G)))
  }{
  show(p1:left_multiplication_map(G); p2:left_multiplication_map(G); p3:left_multiplication_map(G)){
    perm_composition_lefts(G,perm_composition_lefts(G,p1,p2),p3) = perm_composition_lefts(G,p1,perm_composition_lefts(G,p2,p3))
  }
};
/***  event 50 max_exps 46739 net_exps 11133 rules 436520***/

clear_event(id_fun_isa_leftmap);
/***  after 50 composition_of_left_mults_associative;***/

theorem id_fun_isa_leftmap(s:type; G:group(s)){
  is(id_fun(s), left_multiplication_map(G))
  }{
  //using(focus =def G.id)
  };
/***  event 51 max_exps 10806 net_exps 60 rules 204083***/

define left_map_inverse(s:type; G:group(s); lx:left_multiplication_map(G)){
  left_multiplication_map_x(G, G.inv(the(x:s:lx=left_multiplication_map_x(G,x))))};
/***  event 52 max_exps 7909 net_exps 3972 rules 126617***/

theorem left_map_inverse_type(s:type; G:group(s)){
  is(left_map_inverse(G),arrow(left_multiplication_map(G),left_multiplication_map(G)))
  }{
  show(lx:left_multiplication_map(G)){is(left_map_inverse(G,lx),left_multiplication_map(G))}{
    //using(focus =def G.inv(the(x:s:lx=left_multiplication_map_x(G,x))))
    }};
/***  event 53 max_exps 10446 net_exps 141 rules 128911***/

clear_event(left_map_inverse_property);
/***  after 53 left_map_inverse_type;***/

theorem left_map_inverse_property(s:type; 
                                  G:group(s); 
                                  lx:left_multiplication_map(G); 
                                  lx_inv =def left_map_inverse(G,lx); 
                                  focus =def left_map_inverse(s,G)){
  perm_composition_lefts(G,lx,lx_inv) = id_fun(s) &&
  perm_composition_lefts(G,lx_inv,lx) = id_fun(s)
    };
/***  ***/

net_rule_counts()
/***  {
    47;
    {
      apply_arrow_type:8876638;
      assert_truth_internal1:2006605;
      accumulate_types2:1078514;
      safety_noticer_lambda1:389515;
      accumulate_types8:257702;
      notice_safety_universetype:247529;
      accumulate_types1:237978;
      safety_noticer_pi1:216879;
      accumulate_types10:213312;
      assert_equal_internal1:176304;
      accumulate_types6:162372;
      expsubst1:129263;
      compute_expsubst1:94750;
      accumulate_types7:79657;
      truth_noticer_unique1:67306;
      truth_noticer_inhabited1:58399;
      normal_form_step1:39687;
      safety_noticer_lambda2:31179;
      truth_noticer_is1:21202;
      safety_noticer_conservative1:11412;
      truth_noticer_implies4:3921;
      truth_noticer_implies6:3921;
      safety_noticer_forall1:2250;
      safety_noticer_forall2:2250;
      show_core1:1999;
      truth_noticer_unique2:1638;
      truth_noticer_and2:1512;
      safety_noticer_id_1:1488;
      safety_noticer_and3:504;
      safety_noticer_and1:504;
      top_down_safety_and1:504;
      truth_noticer_implies3:440;
      empty_domain:421;
      safety_noticer_subtype:153;
      safety_noticer_pi2:144;
      show_equal2:59;
      congruence_check1:54;
      safety_noticer_the2:16;
      show_noticer_unique1:8;
      negation1:8;
      show_noticer_and1:3;
      accumulate_types5:2;
      show_equal1:1;}}***/

event_net_counts()
/***  {
    48;
    {
      expsubst_cache_constructor:20338;
      varcons:17083;
      is:10505;
      equal:8379;
      apply:6131;
      inhabited:966;
      mvar:734;
      subst_constr:651;
      every:644;
      assert:567;
      conservative:359;
      lambda:319;
      arrow:299;
      unique:241;
      subst_pair_constr:240;
      forall:229;
      pi:118;
      gvar:97;
      and:68;
      the:11;
      dot:5;
      implies:4;
      as_superclass:3;
      uvar:1;}}***/

why_true(is(lx,left_multiplication_map(s,G)))
/***  {
    50;
    {
      truth_of(is(lx,
                  left_multiplication_map(s,G)));
      follows by notice_safety2}}***/

why_true(is(left_map_inverse(s,G),
            arrow(left_multiplication_map(s,G), left_multiplication_map(s,G))))
/***  {
    51;
    {
      truth_of(is(focus,
                  arrow(left_multiplication_map(s,G),
                        left_multiplication_map(s,G))));
      follows by truth_forall from;
      1:truth_of(forall(X:group(s)){
                   is(left_map_inverse(s,X),
                      arrow(left_multiplication_map(s,X),
                            left_multiplication_map(s,X)))})}}***/

why_true(is(left_map_inverse(s,G,lx),
            left_multiplication_map(G)))
/***  {52;unknown}***/


why_safe(arrow(left_multiplication_map(s,G), left_multiplication_map(s,G)))
/***  {
    53;
    {
      safety_of(arrow(left_multiplication_map(s,G),
                      left_multiplication_map(s,G)));
      follows by safety_check3 from;
      1:safety_of(left_multiplication_map(s,G));
      2:safety_of(left_multiplication_map(s,G))}}***/

clear_event(left_mult_group);
/***  after 52 left_map_inverse;***/

define left_mult_group(s:type; G:group(s)){
  obj(group(left_multiplication_map(G))){
    op = perm_composition_lefts(G);
    id = id_fun(s);
    inv = left_map_inverse(G)}};
/***  {
    {
      in 54 left_mult_group;
      1.s:type;
      2.G:group(s);
      3.proved(is(obj([;magma(left_multiplication_map(s,G));]){
                    inv=left_map_inverse(s,G);
                    id=id_fun(s);
                    op=perm_composition_lefts(s,G)},
                  [;semigroup(left_multiplication_map(s,G));]));
      4.goal(is(obj(addroles([gvar:semigroup(left_multiplication_map(s,G))#0],
                             semigroup(left_multiplication_map(s,G))){
                      id:left_multiplication_map(s,G);
                      forall(f:left_multiplication_map(s,G)){
                        and(equal(op(id,f),f),
                            equal(op(f,id),f))};
                      inv:arrow(left_multiplication_map(s,G),
                                left_multiplication_map(s,G))}){
                  inv=left_map_inverse(s,G);
                  id=id_fun(s);
                  op=perm_composition_lefts(s,G)},
                [;group(left_multiplication_map(s,G));]));
      5.PROOF FAILURE;}}***/

/***  

***/

Group:type->type

G:group(s)

f:G.member -> permutation(G.member)

Carry(Group,f)(G.op) = Caley(G).op


