
/** ========================================================================
requires functions and algebra
========================================================================**/

declare_package(`caley);

clear_event(start_caley); /** the event start_caley is not present **/

define start_caley true; /** event 22 max 0 net 0 **/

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

theorem test1(s:type; G:group(s)){is(G.op,associative(s))};

define left_multiplication_map_x(s:type; G:group(s); x:s; input:s){
  G.op(x,input)};



clear_event(left_multiplication_map_isa_permutation);
proof_stepping[0]=0;

theorem left_multiplication_map_isa_permutation(s:type; G:group(s); x:s; lx =def left_multiplication_map_x(G,x)){is(lx,permutation(s))}{
  using(focus =def G.inv(x)){
    show{is(lx,injection(s,s))}{
      show(y:s){unique(preimage(y,lx))} {
        using(pre =def G.op(G.inv(x),y)){
          show(other_pre:preimage(y,lx)){other_pre = pre}}}};
    show{is(lx,surjection(s,s))} {
      show(y:s){inhabited(preimage(y,lx))}{
        using(pre =def G.op(G.inv(x),y))
        }}}};

clear_event(left_multiplication_map);

define left_multiplication_map(s:type; G:group(s)){assert(lx:permutation(s)){exists(x:s){lx = left_multiplication_map_x(s,G,x)}}};

theorem left_map_membership(s:type; G:group(s); x:s){is(left_multiplication_map_x(G,x),left_multiplication_map(G))};

theorem left_map_is_permutation(s:type; G:group(s)){every(left_multiplication_map(G),permutation(s))};

theorem left_map_seed(s:type; G:group(s); lx:left_multiplication_map(G); possible_seeds =def assert(x:s){lx = left_multiplication_map_x(G,x)}){
  unique(possible_seeds) && inhabited(possible_seeds)
  }{
  show(x1:possible_seeds; x2:possible_seeds){x1=x2}};

theorem left_map_subtype_permutation(s:type; G:group(s)){is(left_multiplication_map(G),subtype(permutation(s)))};

theorem composition_of_left_mults(s:type; 
                                  G:group(s); 
                                  p1:left_multiplication_map(G); 
                                  p2:left_multiplication_map(G)){
  is(perm_composition(p1,p2), left_multiplication_map(G))}{
  using(x1:s:p1=left_multiplication_map_x(s,G,x1);
        x2:s:p2=left_multiplication_map_x(s,G,x2);
        xnew =def G.op(x1,x2))};

exp_limit[0] = 250000;

define perm_composition_lefts(s:type; G:group(s)){
  restrict_domain2(permutation(s), permutation(s), permutation(s), perm_composition(s), left_multiplication_map(G), left_multiplication_map(G))
  };

theorem composition_of_left_mults_arrow(s:type; G:group(s)){
  is(perm_composition_lefts(G),
     arrow(left_multiplication_map(G),
           arrow(left_multiplication_map(G), left_multiplication_map(G))))
  };

theorem composition_of_left_mults_associative(s:type; G:group(s)){
  is(perm_composition_lefts(G), associative(left_multiplication_map(G)))
  }{
  show(p1:left_multiplication_map(G); p2:left_multiplication_map(G); p3:left_multiplication_map(G)){
    perm_composition_lefts(G,perm_composition_lefts(G,p1,p2),p3) = perm_composition_lefts(G,p1,perm_composition_lefts(G,p2,p3))
  }
};

clear_event(id_fun_isa_leftmap);

theorem id_fun_isa_leftmap(s:type; G:group(s)){
  is(id_fun(s), left_multiplication_map(G))
  }{
  //using(focus =def G.id)
  };

define left_map_inverse(s:type; G:group(s); lx:left_multiplication_map(G)){
  left_multiplication_map_x(G, G.inv(the(x:s:lx=left_multiplication_map_x(G,x))))};

theorem left_map_inverse_type(s:type; G:group(s)){
  is(left_map_inverse(G),arrow(left_multiplication_map(G),left_multiplication_map(G)))
  }{
  show(lx:left_multiplication_map(G)){is(left_map_inverse(G,lx),left_multiplication_map(G))}{
    //using(focus =def G.inv(the(x:s:lx=left_multiplication_map_x(G,x))))
    }};

clear_event(left_map_inverse_property);

theorem left_map_inverse_property(s:type; 
                                  G:group(s); 
                                  lx:left_multiplication_map(G); 
                                  lx_inv =def left_map_inverse(G,lx); 
                                  focus =def left_map_inverse(s,G)){
  perm_composition_lefts(G,lx,lx_inv) = id_fun(s) &&
  perm_composition_lefts(G,lx_inv,lx) = id_fun(s)
    };

clear_event(left_mult_group);

define left_mult_group(s:type; G:group(s)){
  obj(group(left_multiplication_map(G))){
    op = perm_composition_lefts(G);
    id = id_fun(s);
    inv = left_map_inverse(G)}};


Group:type->type

G:group(s)

f:G.member -> permutation(G.member)

Carry(Group,f)(G.op) = Caley(G).op


