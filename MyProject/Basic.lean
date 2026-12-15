def a: Nat:=11
def b:Nat:=0
def c (x:Nat):Nat:=x+x
#eval a+b*7-1
def add_five: Nat→Nat:=fun (x:Nat)=>x+5
#check add_five
#check add_five 5
def add: Nat→Nat→Nat:=fun (a:Nat) ( b:Nat)=>a+b
#check fun a b:Nat=>a+b
#check fun a:Nat=>fun b:Nat=>a+b
#check fun (a:Nat) ( b:Nat)=>a+b
def add2 (x:Nat) (y:Nat):Nat:=x+y
#check add2

theorem check : a+b=11 :=by
  rfl
