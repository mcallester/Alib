where();

/** ========================================================================
Uses functions
========================================================================**/

clear_event(Schroeder_Bernstein);

exp_limit[0] = 200000;

proof_stepping[0]=0;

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
    show{is(h,surjection(sigma,tau))}{
      show(y:tau){inhabited(preimage(y,h))}{
        using(usef(g(y));
              xx:sigma:usef(xx) && g(y) = g(f(xx));
              named =def f(xx));
        using(not(usef(g(y)))){witness(g(y))}}};
      
      show{is(h,injection(sigma,tau))}{
        show(y:tau; x1:preimage(y,h); x2:preimage(y,h)){x1=x2}{
          show(usef(x1)){x1=x2};
          show(usef(x2)){x1=x2};
          show(not(usef(x1));not(usef(x2))){x1=x2}}}
    }};
