
/** ========================================================================
Some examples of inductive types

The general form of an inductive definition is inductive name (parameters)(indeces){constructor types}

the parmeters or the indeces or both can be absent. Both must be parenthesized.  The parameters
are used as the arguments to a lambda expression and all parameters must be named.  The indeces
are given as arguments to a pi expression and vacuous pi-quantification can be represented by a type
without a bound variable (resulting in an arrow expression).


========================================================================**/

initialize();
/***  {37;done}***/

declare_package(`inductive);
/***  {38;done}***/

clear_event(start_ind_examples);
/***  after 0 initialization;***/

break_on_user_error[0] = 1;
/***  {39;done}***/

define start_ind_examples true;
/***  event 1 max_exps 0 net_exps 0 rules 0***/


/** ========================================================================
the color example
========================================================================**/
inductive color{red:color;green:color;blue:color};
/***  event 2 max_exps 121 net_exps 121 rules 177***/

sugar_noname(intern_exp(`color))
/***  {
    40;
    ind(lambda(s:type){
          ctypes(declcons(decl(red,s),
                          declcons(decl(green,s),
                                   declcons(decl(blue,s)))))})}***/


/** ========================================================================
here we think of the constructor ind as analogous to the Y compinator.
It is defining a type recursively, although in this case the type just
contains the three color constants.  We have three constants that are
elements of the type color.
========================================================================**/

sugar(type_of(intern_exp(`green)))
/***  {41;color}***/


/** ========================================================================
The natural numbers
========================================================================**/

inductive nat{zero:nat;succ:nat=>nat};
/***  event 3 max_exps 131 net_exps 131 rules 225***/

sugar_noname(intern_exp(`nat))
/***  {
    42;
    ind(lambda(s:type){
          ctypes(declcons(decl(zero,s),
                          declcons(decl(succ,arrow(s,s)))))})}***/


/** ========================================================================
Again we think of ind as analogous to the Y combinator which is defining a type recursively.
Here the type nat contains Herbrand universe defined by zero and succ
========================================================================**/

sugar(type_of(intern_exp(`zero)))
/***  {43;nat}***/

sugar(type_of(intern_exp(`succ)))
/***  {44;arrow(nat,nat)}***/


/** ========================================================================
polymorphic lists. Here we have  a parameter but still no indeces.  If only one list is given it is
assumed to be parameters.  If there are indeces but no parameters an empty list of parameters
must be specified.
========================================================================**/

inductive list (alpha:type){nil:list(alpha);cons:alpha=>list(alpha)=>list(alpha)};
/***  event 4 max_exps 550 net_exps 550 rules 1152***/

sugar_noname(intern_exp(`list))
/***  {
    45;
    ind(lambda(f:arrow(type,type),s:type){
          ctypes(declcons(decl(nil,f(s)),
                          declcons(decl(cons,
                                        arrow(s,arrow(f(s),f(s)))))))})}***/
/***  event 4 max_exps 550 net_exps 550 rules 1152***/

/** ========================================================================
    Here the recursion is defining recursively defining f (list).  The recursion defines
a herbrand univers generate by nil and cons but where the element types are specified by a type
parameter which is held constant over the recursion on nil and cons.  Parameters are held constant
over the recursion.  Indeces can vary within the recursion as we will see in the next example.
========================================================================**/

sugar_noname(type_of(intern_exp(`nil)))
/***  {46;pi(s:type){list(s)}}***/

sugar_noname(type_of(intern_exp(`cons)))
/***  {
    47;
    pi(s:type){
      arrow(s,arrow(list(s),list(s)))}}***/


/** ========================================================================
For a type alpha and a nat n, vector type Vec(s,n) is the subtype of list(alpha) that are of lenfgth n
(not an actual subtype).

This example used hierarchical names (similar to Lean) where the expptr vec..nat is treated as a symbol (a name).
Single dot is reserved for extracting "attributes" or "fields" from an object.
========================================================================**/

clear_event(vec);
/***  after 4 list;***/

inductive vec (alpha:type)(nat){vec..nil:alpha=>vec(alpha,zero);vec..cons:alpha=>pi(n:nat){vec(alpha,n)=>vec(alpha,succ(n))}};
/***  event 5 max_exps 955 net_exps 955 rules 2774***/

sugar_noname(intern_exp(`vec))
/***  {
  48;
  ind(lambda(f:arrow(type,arrow(nat,type)),
	     s:type){
	ctypes(declcons(decl(vec..nil,
			     arrow(s,f(s,zero))),
			declcons(decl(vec..cons,
				      arrow(s,
					    pi(x:nat){
					      arrow(f(s,x),f(s,succ(x)))})))))})}***/


/** ========================================================================
Here the recursion is define f (vec).  The parameter is held constant over the recursion while the different
lengths are mutually recursive.  In general indeces allow mutual recursion between the index arguments.
========================================================================**/

sugar(type_of(intern_exp(`{vec..nil})))
/***  {
  51;
  pi(s:type){arrow(s,vec(s,zero))}}***/

sugar(type_of(intern_exp(`{vec..cons})))
/***  {
  49;
  pi(s:type){
    arrow(s,
	  pi(x:nat){
	    arrow(vec(s,x),vec(s,succ(x)))})}}***/


/** ========================================================================
mutual recursion between bool and nat expressions.
========================================================================**/

inductive  kind{ nat_kind:kind;  bool_kind:kind};
/***  event 6 max_exps 75 net_exps 75 rules 231***/

inductive exp()(kind) {
  nat_to_exp:nat=>exp(nat_kind);
  trueexp:exp(bool_kind);
  falseexp:exp(bool_kind);
  if:exp(bool_kind)=>exp(nat_kind)=>exp(nat_kind)=>exp(nat_kind);
  };
/***  event 7 max_exps 620 net_exps 620 rules 1162***/


/** ========================================================================
 //equality as an inductive type. For s a type and x,y:s we have that ind_equal(s,x,y) is inhabited iff
x == y.
========================================================================**/

inductive ind_equal (s:type)(s;s){id:pi(x:s){ind_equal(x,x)}};
/***  event 8 max_exps 679 net_exps 679 rules 2621***/
