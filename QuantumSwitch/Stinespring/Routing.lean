import QuantumSwitch.Channels.Append

/-!
# The physical circuit of Figure S2(b) (ABA with dilation outputs)

The target is routed through the early query on the control-0 branch and
through the late query on control 1. In both branches the intervening call
uses exactly the target. The environment outputs are retained coherently.
The only channel-dependent gates are the two dilation calls and one use of B.
-/

namespace QuantumSwitch.ABA

open QIT Matrix
open QuantumSwitch.Wires

noncomputable section

universe u v

section Registers

variable (T : Type u) (E : Type v)

/-- Route a data wire to the first slot, retaining the other wire in memory. -/
def routeEarly : ((Fin 2 × T) × T) ≃ T × (Fin 2 × T) where
  toFun
    | ((c,t),d) => (if c = 0 then t else d, c, if c = 0 then d else t)
  invFun
    | (x,c,d) => ((c,if c = 0 then x else d), if c = 0 then d else x)
  left_inv := by
    rintro ⟨⟨c,t⟩,d⟩
    by_cases h : c = 0 <;> simp [h]
  right_inv := by
    rintro ⟨x,c,d⟩
    by_cases h : c = 0 <;> simp [h]

/-- Unroute the early slot before B, retaining its environment i. -/
def routeBeforeB : ((T × E) × (Fin 2 × T)) ≃ T × ((Fin 2 × T) × E) where
  toFun
    | ((x,i),c,d) => (if c = 0 then x else d, (c, if c = 0 then d else x), i)
  invFun
    | (x,(c,d),i) => ((if c = 0 then x else d,i), c, if c = 0 then d else x)
  left_inv := by
    rintro ⟨⟨x,i⟩,c,d⟩
    by_cases h : c = 0 <;> simp [h]
  right_inv := by
    rintro ⟨x,⟨c,d⟩,i⟩
    by_cases h : c = 0 <;> simp [h]

/-- Reorder wires so the late call always acts on the first factor.
At control 0 this is the auxiliary, at control 1 it is B's output. -/
def routeAfterB : (T × ((Fin 2 × T) × E)) ≃ T × ((Fin 2 × T) × E) where
  toFun
    | (x,(c,d),i) => (if c = 0 then d else x, (c, if c = 0 then x else d), i)
  invFun
    | (z,(c,t),i) => (if c = 0 then t else z, (c, if c = 0 then z else t), i)
  left_inv := by
    rintro ⟨x,⟨c,d⟩,i⟩
    by_cases h : c = 0 <;> simp [h]
  right_inv := by
    rintro ⟨z,⟨c,t⟩,i⟩
    by_cases h : c = 0 <;> simp [h]

/-- Restore target and auxiliary roles while retaining chronological labels (i,k). -/
def restore : ((T × E) × ((Fin 2 × T) × E)) ≃ (Fin 2 × T) × (E × (T × E)) where
  toFun
    | ((z,k),(c,t),i) => ((c, if c = 0 then t else z), i, (if c = 0 then z else t), k)
  invFun
    | ((c,x),i,d,k) => ((if c = 0 then d else x,k), (c, if c = 0 then x else d), i)
  left_inv := by
    rintro ⟨⟨z,k⟩,⟨c,t⟩,i⟩
    by_cases h : c = 0 <;> simp [h]
  right_inv := by
    rintro ⟨⟨c,x⟩,i,d,k⟩
    by_cases h : c = 0 <;> simp [h]

/-- The final controlled exchange acts only on the two environment registers. -/
def exchange : ((Fin 2 × T) × (E × (T × E))) ≃ (Fin 2 × T) × (E × (T × E)) where
  toFun
    | ((c,x),i,d,k) => ((c,x), if c = 0 then i else k, d, if c = 0 then k else i)
  invFun
    | ((c,x),i,d,k) => ((c,x), if c = 0 then i else k, d, if c = 0 then k else i)
  left_inv := by
    rintro ⟨⟨c,x⟩,i,d,k⟩
    by_cases h : c = 0 <;> simp [h]
  right_inv := by
    rintro ⟨⟨c,x⟩,i,d,k⟩
    by_cases h : c = 0 <;> simp [h]

end Registers

section Preparation

variable {T : Type u} [Fintype T] [DecidableEq T]

def prepareIso (φ : PureVector T) : ReferenceIsometry (Fin 2 × T) (T × (Fin 2 × T)) :=
  (ReferenceIsometry.ofEquiv (routeEarly T)).comp (appendPure (Fin 2 × T) φ)

def prepare (φ : PureVector T) : Channel (Fin 2 × T) (T × (Fin 2 × T)) :=
  Channel.ofReferenceIsometry (prepareIso φ)

end Preparation

section Operations

variable (T : Type u) (E : Type v)
variable [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E]

def beforeB : Channel ((T × E) × (Fin 2 × T)) (T × ((Fin 2 × T) × E)) :=
  Channel.reindex (routeBeforeB T E)

def afterB : Channel (T × ((Fin 2 × T) × E)) (T × ((Fin 2 × T) × E)) :=
  Channel.reindex (routeAfterB T E)

def finish : Channel ((T × E) × ((Fin 2 × T) × E)) (Fin 2 × T) :=
  (Channel.traceOutRight (Fin 2 × T) (E × (T × E))).comp
    ((Channel.reindex (exchange T E)).comp (Channel.reindex (restore T E)))

variable {T}

def intervene (B : Channel T T) :
    Channel ((T × E) × (Fin 2 × T)) (T × ((Fin 2 × T) × E)) :=
  (afterB T E).comp
    ((B.prod (Channel.idChannel ((Fin 2 × T) × E))).comp (beforeB T E))

variable {E}

/-- Both isometry slots are filled with the same gate, with the single
intervening ordinary query inside a channel-independent pair of routings. -/
def circuit (φ : PureVector T) (VA : Channel T (T × E)) (B : Channel T T) :
    Channel (Fin 2 × T) (Fin 2 × T) :=
  (finish T E).comp
    ((VA.prod (Channel.idChannel ((Fin 2 × T) × E))).comp
      ((intervene E B).comp
        ((VA.prod (Channel.idChannel (Fin 2 × T))).comp (prepare φ))))

end Operations

end

end QuantumSwitch.ABA
