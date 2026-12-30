where();
/***  {after 29 restrict_domain2;}***/

/** ========================================================================
Uses functions
========================================================================**/

clear_event(Schroeder_Bernstein);
/***  after 29 restrict_domain2;***/

exp_limit[0] = 200000;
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
        h =def lambda(x:sigma){if(usef(x),f(x),the(y:tau){g(y)=x})}){
    show{is(h,surjection(sigma,tau))}{
      show(y:tau){inhabited(preimage(y,h))}{
        using(usef(g(y));
              xx:sigma:{usef(xx) && g(y) = g(f(xx))};
              named =def f(xx));
        using(not(usef(g(y)))){witness(g(y))}}};
    
    show{is(h,injection(sigma,tau))}{
      show(y:tau; x1:preimage(y,h); x2:preimage(y,h)){x1=x2}{
        show(usef(x1)){x1=x2};
        show(usef(x2)){x1=x2};
        show(not(usef(x1));not(usef(x2))){x1=x2}}}}};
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
                 lambda(x_2:sigma){
                   or(not(inhabited(preimage(tau,sigma,x_2,g))),
                      exists(x_3:sigma){
                        and(f_2(x_3),
                            equal(x_2,g(f(x_3))))})}});
      9.x:sigma;
      10.intern_cps_if;
      11.intern_cps_if_case2(not(usef(x)));
      12.goal(exists(x_2:tau){equal(g(x_2),x)});
      13.PROOF FAILURE;}}***/

why_true(not(usef(x)))
/***  {
    44;
    {
      truth_of(not(usef(x)));
      follows by user_assumption}}***/

why_true(not(or(not(inhabited(preimage(tau,sigma,x,g))),
                      exists(x_3:sigma){
                        and(usef(x_3),
                            equal(x,g(f(x_3))))})))
/***  {
    45;
    {
      truth_of(not(or(not(inhabited(preimage(tau,sigma,x,g))),
                      exists(x_2:sigma){
                        and(usef(x_2),
                            equal(x,g(f(x_2))))})));
      follows by truth_transfer from;
      1:truth_of(not(usef(x)));
      2:same_find(not(or(not(inhabited(preimage(tau,sigma,x,g))),
                         exists(x_2:sigma){
                           and(usef(x_2),
                               equal(x,g(f(x_2))))})),
                  not(usef(x)))}}***/
