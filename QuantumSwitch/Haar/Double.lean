import QuantumSwitch.Haar.Best

/-!
# Commuting polynomial projections in the two independent frame variables

Witnesses are finite sums of separated continuous functions. No measurable
selection or extension beyond the given homogeneous degrees is needed.
-/

open QIT Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    {ι : K ↪ E} {n m : ℕ} {f g : Cont E}

def crossC (u v : Func E) (hu : Continuous u) (hv : Continuous v) : Cont E :=
  ⟨fun X => u X.1 * v X.2,(hu.comp continuous_fst).mul (hv.comp continuous_snd)⟩

structure Square (ι : K ↪ E) (f a b p : Cont E) : Prop where
  left : ∀ V, Projects ι (fun U => f (U,V)) (fun U => a (U,V))
  right : ∀ U, Projects ι (fun V => f (U,V)) (fun V => b (U,V))
  left' : ∀ V, Projects ι (fun U => b (U,V)) (fun U => p (U,V))
  right' : ∀ U, Projects ι (fun V => a (U,V)) (fun V => p (U,V))

variable [Fintype K] [DecidableEq K]

def Splits (ι : K ↪ E) (n m : ℕ) (f : Cont E) : Prop :=
  ∃ a b : Cont E, ∃ p : BiPoly E K, Lowered n m p ∧ Square ι f a b (ev ι p)

namespace Splits

theorem zero (ι : K ↪ E) (n m : ℕ) : Splits ι n m 0 := by
  refine ⟨0,0,0,Lowered.zero _ _,?_⟩
  rw [map_zero]
  exact ⟨fun _ => Projects.zero ι,fun _ => Projects.zero ι,
    fun _ => Projects.zero ι,fun _ => Projects.zero ι⟩

theorem add (h : Splits ι n m f) (k : Splits ι n m g) : Splits ι n m (f+g) := by
  obtain ⟨a,b,p,hp,hs⟩ := h
  obtain ⟨c,d,q,hq,ht⟩ := k
  refine ⟨a+c,b+d,p+q,hp.add hq,?_⟩
  rw [map_add]
  exact ⟨fun V => (hs.left V).add (ht.left V),fun U => (hs.right U).add (ht.right U),
    fun V => (hs.left' V).add (ht.left' V),fun U => (hs.right' U).add (ht.right' U)⟩

theorem smul (h : Splits ι n m f) (z : ℂ) : Splits ι n m (z • f) := by
  obtain ⟨a,b,p,hp,hs⟩ := h
  refine ⟨z • a,z • b,z • p,hp.smul z,?_⟩
  rw [map_smul]
  exact ⟨fun V => (hs.left V).smul z,fun U => (hs.right U).smul z,
    fun V => (hs.left' V).smul z,fun U => (hs.right' U).smul z⟩

theorem sum {I : Type} (s : Finset I) {F : I → Cont E}
    (h : ∀ i ∈ s, Splits ι n m (F i)) : Splits ι n m (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero ι n m
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem tensor (ι : K ↪ E) (hd : Fintype.card K < Fintype.card E) (x y : E × K)
    {p q : Poly E K} (hp : p.IsHomogeneous n) (hq : q.IsHomogeneous m) :
    Splits ι n m (bra ι x y (pureTensor p q)) := by
  obtain ⟨u,hu,h₀,ha⟩ := project_entry ι x hd hp
  obtain ⟨v,hv,h₁,hb⟩ := project_entry ι y hd hq
  refine ⟨crossC _ _ ha.out hb.cont,crossC _ _ ha.cont hb.out,pureTensor u v,
    ⟨BiHom.tensor hu hv,?_⟩,?_⟩
  · rintro (he|he)
    · simp [h₀ he,pureTensor]
    · simp [h₁ he,pureTensor]
  have he (U V : Frame E) : bra ι x y (pureTensor p q) (U,V) =
      oneBra ι x p U * oneBra ι y q V := by
    rw [bra_apply,ev_apply,bvalue_tensor]
    simp only [oneBra,evaluate]
    ac_rfl
  have ht (U V : Frame E) : ev ι (pureTensor u v) (U,V) =
      evaluate ι u U * evaluate ι v V := by rw [ev_apply,bvalue_tensor]; rfl
  constructor
  · intro V
    simp only [he,crossC,ContinuousMap.coe_mk]
    simpa only [Pi.smul_def,smul_eq_mul,mul_comm] using ha.smul (oneBra ι y q V)
  · intro U
    simp only [he]
    exact hb.smul (oneBra ι x p U)
  · intro V
    simp only [ht,crossC,ContinuousMap.coe_mk]
    simpa only [Pi.smul_def,smul_eq_mul,mul_comm] using ha.smul (evaluate ι v V)
  · intro U
    simp only [ht]
    exact hb.smul (evaluate ι u U)

theorem entry (ι : K ↪ E) (hd : Fintype.card K < Fintype.card E) (x y : E × K)
    {p : BiPoly E K} (hp : BiHom n m p) : Splits ι n m (bra ι x y p) := by
  refine hp.induction (P := fun p => Splits ι n m (bra ι x y p)) ?_ ?_ ?_ ?_
  · rw [map_zero]; exact zero _ _ _
  · intro p q h k; rw [map_add]; exact h.add k
  · intro z p h; rw [map_smul]; exact h.smul z
  exact fun _ hu _ hv => tensor ι hd x y hu hv

end Splits
end QuantumSwitch.Haar
