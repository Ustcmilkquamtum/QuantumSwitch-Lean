import QuantumSwitch.Haar.Forms
import QuantumSwitch.Haar.BiLevels
import QuantumSwitch.Haar.Mixed

/-! # Two-variable adjoint and bandwidth for products of coordinates -/

open QIT MvPolynomial Matrix MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Haar

variable {E K : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype K] [DecidableEq K]
  (ι : K ↪ E) {n m : ℕ} {b c : Tone} {p q : BiPoly E K}

abbrev ev := (full ι).two (full ι)

theorem ev_apply (p : BiPoly E K) (U : Pairs E) :
    ev ι p U = bvalue (cols ι U.1) (cols ι U.2) p := by
  have he (V : Frame E) : (full ι).sample V = cols ι V := by
    ext a i
    exact value_X _ _ _
  rw [ev,Model.two_apply,he,he]

def bra (x y : E × K) : BiPoly E K →ₗ[ℂ] Cont E :=
  (LinearMap.mul ℂ (Cont E) (star (ev ι (pureTensor (X x) (X y))))).comp (ev ι).toLinearMap

def diff (x y : E × K) : BiPoly E K →ₗ[ℂ] Cont E where
  toFun p := ev ι (mixed x y p)
  map_add' := by intro p q; rw [mixed_add,map_add]
  map_smul' := by intro z p; rw [mixed_smul,map_smul]; rfl

theorem bra_apply (x y : E × K) (q : BiPoly E K) (U : Pairs E) :
    bra ι x y q U =
      conj (U.1.val x.1 (ι x.2)) * conj (U.2.val y.1 (ι y.2)) * ev ι q U := by
  change conj (ev ι (pureTensor (X x) (X y)) U) * ev ι q U = _
  obtain ⟨a,i⟩ := x
  obtain ⟨d,l⟩ := y
  rw [ev_apply,bvalue_tensor,value_X,value_X,map_mul]
  rfl

theorem bip_bra (x y : E × K) (p q : BiPoly E K) :
    bip (ev ι p) (bra ι x y q) = bip (ev ι (pureTensor (X x) (X y) * p)) (ev ι q) := by
  rw [map_mul,bip_def,bip_def]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  change conj (ev ι p U) * (conj (ev ι (pureTensor (X x) (X y)) U) * ev ι q U) =
    conj (ev ι (pureTensor (X x) (X y)) U * ev ι p U) * ev ι q U
  rw [map_mul]
  ac_rfl

def multiplier (D : ℕ) (k : Tone) : ℂ := (D + (k.1 : ℂ)) * (D + (k.2 : ℂ))

theorem bip_diff (x y : E × K) (hp : p ∈ component E K n m b)
    (hq : q ∈ component E K (n+1) (m+1) c) :
    bip (ev ι p) (diff ι x y q) =
      multiplier (Fintype.card E) (c-b) * bip (ev ι p) (bra ι x y q) := by
  refine (Form.of_maps (ev ι).toLinearMap (diff ι x y)).ext_tensor
    ((Form.of_maps (ev ι).toLinearMap (bra ι x y)).scale (multiplier (Fintype.card E) (c-b)))
    ?_ hp hq
  intro f hf g hg u hu v hv
  change bip (ev ι (pureTensor f g)) (ev ι (mixed x y (pureTensor u v))) =
    _ * bip (ev ι (pureTensor f g)) (bra ι x y (pureTensor u v))
  rw [bip_bra,tensor_mul,mixed_tensor,ev,Model.two_ip, Model.two_ip]
  obtain ⟨a,i⟩ := x
  obtain ⟨d,l⟩ := y
  rw [adjoint_block ι a i (level_casimir hf) (level_casimir hu),
    adjoint_block ι d l (level_casimir hg) (level_casimir hv)]
  simp only [multiplier, Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
  ring

theorem bip_bra_band (x y : E × K) (hp : p ∈ component E K n m b)
    (hq : q ∈ component E K (n+1) (m+1) c)
    (h : ¬ (|(c-b).1| ≤ (n : ℤ) ∧ |(c-b).2| ≤ (m : ℤ))) :
    bip (ev ι p) (bra ι x y q) = 0 := by
  refine (Form.of_maps (ev ι).toLinearMap (bra ι x y)).ext_tensor Form.zero ?_ hp hq
  intro f hf g hg u hu v hv
  change bip (ev ι (pureTensor f g)) (bra ι x y (pureTensor u v)) = 0
  rw [bip_bra,tensor_mul,ev,Model.two_ip]
  obtain ⟨a,i⟩ := x
  obtain ⟨d,l⟩ := y
  by_cases h₁ : |c.1-b.1| ≤ (n : ℤ)
  · rw [mul_band _ d l hg hv (fun h₂ => h ⟨h₁,h₂⟩),mul_zero]
  rw [mul_band _ a i hf hu h₁,zero_mul]

end QuantumSwitch.Haar
