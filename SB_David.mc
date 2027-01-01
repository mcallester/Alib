where();
/***  {after 29 restrict_domain2;}***/

/** ========================================================================
Uses functions
========================================================================**/

clear_event(Schroeder_Bernstein);
/***  after 29 restrict_domain2;***/

exp_limit[0] = 200000;
/***  {42;done}***/

proof_stepping[0]=1;
/***  {43;done}***/

theorem Schroeder_Bernstein (
                             tau:type;
                             sigma:type;
                             inhabited(injection(sigma,tau));
                             inhabited(injection(tau,sigma))){
  inhabited(bijection(tau,sigma))
  }{
  using(f:injection(sigma,tau);
        g:injection(tau,sigma);
        usef =mu lambda(x:sigma){not(inhabited(preimage(x,g))) || exists(xx:sigma){usef(xx) && x = g(f(xx))}}; //would like to say is(x, g(some f(some usef)))
        h =def lambda(x:sigma){if(usef(x),f(x),the(y:tau){g(y)=x})}
       ) {
      /* show{is(h,surjection(sigma,tau))}{ */
      /*   show(y:tau){inhabited(preimage(y,h))}{ */
      /*     using(usef(g(y)); */
      /*           xx:sigma:{usef(xx) && g(y) = g(f(xx))}; */
      /*           named =def f(xx)); */
      /*     using(not(usef(g(y)))){witness(g(y))}}}; */
      
      /* show{is(h,injection(sigma,tau))}{ */
      /*   show(y:tau; x1:preimage(y,h); x2:preimage(y,h)){x1=x2}{ */
      /*     show(usef(x1)){x1=x2}; */
      /*     show(usef(x2)){x1=x2}; */
      /*     show(not(usef(x1));not(usef(x2))){x1=x2}}} */
    }};
/***  ***/



step();
/***  {
    {
      in 30 Schroeder_Bernstein;
      1.tau:type;
      2.sigma:type;
      3.show_assume(inhabited(injection(sigma,tau)));
      4.show_assume(inhabited(injection(tau,sigma)));
      5.goal(inhabited(bijection(tau,sigma)));
      6.f:injection(sigma,tau);
      7.g:injection(tau,sigma);
      8.define(usef,
               mu(f_2:arrow(sigma,bool)){
                 lambda(x:sigma){
                   or(not(inhabited(preimage(tau,sigma,x,g))),
                      exists(x_2:sigma){
                        and(f_2(x_2),
                            equal(x,g(f(x_2))))})}});
      9.proved(inhabited(bijection(tau,sigma)));
      10.proof stepping breakpoint;
      11.BREAKPOINT;}}***/

why_true(inhabited(bijection(tau,sigma)))
/***  {
    44;
    {
      truth_of(inhabited(bijection(tau,sigma)));
      follows by equality_propagation from;
      1:truth_of(exists(f_2:arrow(tau,sigma)){
                   and(is(f_2,injection(tau,sigma)),
                       is(f_2,surjection(tau,sigma)))});
      2:same_find(inhabited(bijection(tau,sigma)),
                  exists(f_2:arrow(tau,sigma)){
                    and(is(f_2,injection(tau,sigma)),
                        is(f_2,surjection(tau,sigma)))})}}***/
why(1)
/***  {
    45;
    {
      truth_of(exists(f_2:arrow(tau,sigma)){
                 and(is(f_2,injection(tau,sigma)),
                     is(f_2,surjection(tau,sigma)))});
      follows by habitation_witness from;
      1:truth_of(is([g@arrow(tau,sigma)#0],
                    assert(f_2:arrow(tau,sigma)){
                      and(is(f_2,injection(tau,sigma)),
                          is(f_2,surjection(tau,sigma)))}));
      2:truth_of(start_functions)}}***/


why_true(is(g,bijection(tau,sigma)))
/***  {
    59;
    {
      truth_of(is(g,bijection(tau,sigma)));
      follows by classify3 from;
      1:truth_of(is(g,
                    assert(f_2:arrow(tau,sigma)){
                      and(is(f_2,injection(tau,sigma)),
                          is(f_2,surjection(tau,sigma)))}));
      2:same_find(bijection(tau,sigma),
                  assert(f_2:arrow(tau,sigma)){
                    and(is(f_2,injection(tau,sigma)),
                        is(f_2,surjection(tau,sigma)))})}}***/
why(1)
/***  {
    60;
    {
      truth_of(is(g,
                  assert(f_2:arrow(tau,sigma)){
                    and(is(f_2,injection(tau,sigma)),
                        is(f_2,surjection(tau,sigma)))}));
      follows by classify1 from;
      1:truth_of(is([g@assert(f_2:arrow(tau,sigma)){
                       and(is(f_2,injection(tau,sigma)),
                           is(f_2,surjection(tau,sigma)))}#0],
                    assert(f_2:arrow(tau,sigma)){
                      and(is(f_2,injection(tau,sigma)),
                          is(f_2,surjection(tau,sigma)))}));
      2:same_find([g@assert(f_2:arrow(tau,sigma)){
                     and(is(f_2,injection(tau,sigma)),
                         is(f_2,surjection(tau,sigma)))}#0],
                  g)}}***/
why(1)
/***  {
    61;
    {
      truth_of(is([g@assert(f_2:arrow(tau,sigma)){
                     and(is(f_2,injection(tau,sigma)),
                         is(f_2,surjection(tau,sigma)))}#0],
                  assert(f_2:arrow(tau,sigma)){
                    and(is(f_2,injection(tau,sigma)),
                        is(f_2,surjection(tau,sigma)))}));
      follows by notice_safety2}}***/

whyup()
/***  {
    62;
    {
      truth_of(is(g,
                  assert(f_2:arrow(tau,sigma)){
                    and(is(f_2,injection(tau,sigma)),
                        is(f_2,surjection(tau,sigma)))}));
      follows by classify1 from;
      1:truth_of(is([g@assert(f_2:arrow(tau,sigma)){
                       and(is(f_2,injection(tau,sigma)),
                           is(f_2,surjection(tau,sigma)))}#0],
                    assert(f_2:arrow(tau,sigma)){
                      and(is(f_2,injection(tau,sigma)),
                          is(f_2,surjection(tau,sigma)))}));
      2:same_find([g@assert(f_2:arrow(tau,sigma)){
                     and(is(f_2,injection(tau,sigma)),
                         is(f_2,surjection(tau,sigma)))}#0],
                  g)}}***/

why(2)
/***  {
    63;
    {
      same_find([g@assert(f_2:arrow(tau,sigma)){
                   and(is(f_2,injection(tau,sigma)),
                       is(f_2,surjection(tau,sigma)))}#0],
                g);
      follows by same_find from;
      1:union([g@assert(f_2:arrow(tau,sigma)){
                 and(is(f_2,injection(tau,sigma)),
                     is(f_2,surjection(tau,sigma)))}#0],
              g)}}***/

why(1)
/***  {
    64;
    {
      union([g@assert(f_2:arrow(tau,sigma)){
               and(is(f_2,injection(tau,sigma)),
                   is(f_2,surjection(tau,sigma)))}#0],
            g);
      follows by assert_binding1 from;
      1:truth_of(is([g@arrow(tau,sigma)#0],
                    assert(f_2:arrow(tau,sigma)){
                      and(is(f_2,injection(tau,sigma)),
                          is(f_2,surjection(tau,sigma)))}))}}***/


why(1)
/***  {
    65;
    {
      truth_of(is([g@arrow(tau,sigma)#0],
                  assert(f_2:arrow(tau,sigma)){
                    and(is(f_2,injection(tau,sigma)),
                        is(f_2,surjection(tau,sigma)))}));
      follows by equality_propagation from;
      1:truth_of(and(is([g@arrow(tau,sigma)#0],
                        injection(tau,sigma)),
                     is([g@arrow(tau,sigma)#0],
                        surjection(tau,sigma))));
      2:same_find(is([g@arrow(tau,sigma)#0],
                     assert(f_2:arrow(tau,sigma)){
                       and(is(f_2,injection(tau,sigma)),
                           is(f_2,surjection(tau,sigma)))}),
                  and(is([g@arrow(tau,sigma)#0],
                         injection(tau,sigma)),
                      is([g@arrow(tau,sigma)#0],
                         surjection(tau,sigma))))}}***/

why(1)
/***  {
    66;
    {
      truth_of(and(is([g@arrow(tau,sigma)#0],
                      injection(tau,sigma)),
                   is([g@arrow(tau,sigma)#0],
                      surjection(tau,sigma))));
      follows by safety_noticer_and4 from;
      1:truth_of(is([g@arrow(tau,sigma)#0],
                    injection(tau,sigma)));
      2:truth_of(is([g@arrow(tau,sigma)#0],
                    surjection(tau,sigma)))}}***/

why(2)
/***  {
    67;
    {
      truth_of(is([g@arrow(tau,sigma)#0],
                  surjection(tau,sigma)));
      follows by equality_propagation from;
      1:truth_of(forall(x:sigma){
                   inhabited(preimage(tau,
                                      sigma,
                                      x,
                                      [g@arrow(tau,sigma)#0]))});
      2:same_find(is([g@arrow(tau,sigma)#0],
                     surjection(tau,sigma)),
                  forall(x:sigma){
                    inhabited(preimage(tau,
                                       sigma,
                                       x,
                                       [g@arrow(tau,sigma)#0]))})}}***/


why(1)
/***  {
    68;
    {
      truth_of(forall(x:sigma){
                 inhabited(preimage(tau,
                                    sigma,
                                    x,
                                    [g@arrow(tau,sigma)#0]))});
      follows by notice_safety_forall1 from;
      1:truth_of(inhabited(preimage(tau,
                                    sigma,
                                    [gvar:sigma#0],
                                    [g@arrow(tau,sigma)#0])))}}***/

why(1)
/***  {
    69;
    {
      truth_of(inhabited(preimage(tau,
                                  sigma,
                                  [gvar:sigma#0],
                                  [g@arrow(tau,sigma)#0])));
      follows by equality_propagation from;
      1:truth_of(exists(x:tau){
                   equal(g(x),[gvar:sigma#0])});
      2:same_find(inhabited(preimage(tau,
                                     sigma,
                                     [gvar:sigma#0],
                                     [g@arrow(tau,sigma)#0])),
                  exists(x:tau){
                    equal(g(x),[gvar:sigma#0])})}}***/

why(1)
/***  {
    70;
    {
      truth_of(exists(x:tau){
                 equal(g(x),[gvar:sigma#0])});
      follows by downward_safety_the from;
      1:safety_of(the(assert(x:tau){
                        equal(g(x),[gvar:sigma#0])}))}}***/

why(1)
/***  {
    71;
    {
      safety_of(the(assert(x:tau){
                      equal(g(x),[gvar:sigma#0])}));
      follows by upward_safety_check2 from;
      1:safety_of(assert(x:tau){
                    equal(g(x),[gvar:sigma#0])})}}***/


sugar(type_of(intern_exp(`g)))
/***  {57;injection(tau,sigma)}***/

class_of(injection(tau,sigma))
/***  {
    58;
    1:assert(f_2:arrow(tau,sigma)){
      forall(x:sigma){
        unique(preimage(tau,sigma,x,f_2))}};
    2:injection(tau,sigma);
    3:[;injection(tau);](sigma);}***/

class_of(g)
/***  {
    54;
    1:g;
    2:[g@[;bijection(tau);](sigma)#0];
    3:[g@bijection(tau,sigma)#0];
    4:[g@assert(f_2:arrow(tau,sigma)){
         and(is(f_2,injection(tau,sigma)),
             is(f_2,surjection(tau,sigma)))}#0];
    5:[g@[;surjection(tau);](sigma)#0];
    6:[g@assert(f_2:arrow(tau,sigma)){
         forall(x:sigma){
           inhabited(preimage(tau,sigma,x,f_2))}}#0];
    7:[g@surjection(tau,sigma)#0];
    8:[g@assert(f_2:arrow(tau,
                          assert(x:sigma){
                            exists(x_2:tau){equal(x,g(x_2))}})){
         forall(x:assert(x:sigma){
                  exists(x_2:tau){equal(x,g(x_2))}}){
           inhabited(preimage(tau,
                              assert(x_2:sigma){
                                exists(x_3:tau){equal(x_2,g(x_3))}},
                              x,
                              f_2))}}#0];
    9:[g@surjection(tau,
                    assert(x:sigma){
                      exists(x_2:tau){equal(x,g(x_2))}})#0];
    10:[g@assert(f_2:arrow(tau,
                           assert(x:sigma){
                             exists(x_2:tau){equal(x,g(x_2))}})){
          forall(x:assert(x:sigma){
                   exists(x_2:tau){equal(x,g(x_2))}}){
            unique(preimage(tau,
                            assert(x_2:sigma){
                              exists(x_3:tau){equal(x_2,g(x_3))}},
                            x,
                            f_2))}}#0];
    11:[g@injection(tau,
                    assert(x:sigma){
                      exists(x_2:tau){equal(x,g(x_2))}})#0];
    12:[g@arrow(tau,
                assert(x:sigma){
                  exists(x_2:tau){
                    equal(x,
                          [g@arrow(tau,sigma)#0](x_2))}})#0];
    13:[g@arrow(tau,sigma)#0];
    14:[g@[;injection(tau);](sigma)#0];
    15:[g@assert(f_2:arrow(tau,sigma)){
          forall(x:sigma){
            unique(preimage(tau,sigma,x,f_2))}}#0];
    16:[g@arrow(tau,
                assert(x:sigma){
                  exists(x_2:tau){equal(x,g(x_2))}})#0];
    17:[g@assert(f_2:arrow(tau,
                           assert(x:sigma){
                             exists(x_2:tau){equal(x,g(x_2))}})){
          and(is(f_2,
                 injection(tau,
                           assert(x:sigma){
                             exists(x_2:tau){equal(x,g(x_2))}})),
              is(f_2,
                 surjection(tau,
                            assert(x:sigma){
                              exists(x_2:tau){equal(x,g(x_2))}})))}#0];
    18:[g@bijection(tau,
                    assert(x:sigma){
                      exists(x_2:tau){equal(x,g(x_2))}})#0];}***/
