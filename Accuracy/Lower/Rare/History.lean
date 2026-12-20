import Accuracy.Lower.Rare.ActiveEffect
import Paper.Exact.Dimension

/-!
# Physical histories in chronological order

The alternating schedule and its purification are fixed before the
channels are chosen. Every channel at a physical time acts on the
entire code register. Neither the flags nor any private coordinates
are supplied to later circuit operations.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (Pair Family Base Space atom sector lines bell
  atom_mem weight_prod weight_reindex)

variable {k n : ℕ}

abbrev Operations (k n : ℕ) := Family (Wire k) (Emission k) n
abbrev Positions (n : ℕ) := Finset (Fin n)
abbrev Log (C : Protocol k n) := (Fin n → Emission k) × C.env
abbrev RecordSpace (C : Protocol k n) := Log C × Pair k
abbrev Vector (C : Protocol k n) := RecordSpace C → ℂ
abbrev State (C : Protocol k n) := Space C (Emission k) (Fin k) → ℂ

def filling (D : Positions n) (P : Probability)
    (A B : Branches k (Emission k)) : Operations k n :=
  fun s => if s ∈ D then A.kraus P 0 else B.kraus P 1

def base (D : Positions n) (P : Probability) (A B : Branches k (Emission k)) :
    Base (Wire k) (Emission k) n where
  family := filling D P A B
  iso s := by
    unfold filling
    split
    · exact A.kraus_iso P 0
    · exact B.kraus_iso P 1

theorem bounded (D : Positions n) (P : Probability) {A B : Branches k (Emission k)}
    (ha : A.active = active k) (hb : B.active = active k) :
    ConditionalBound (active k) (base D P A B) P.p := by
  intro s
  by_cases h : s ∈ D
  · simpa only [base,filling,ite_eq_left h,ha] using active_bound A P 0
  · simpa only [base,filling,ite_eq_right h,hb] using active_bound B P 1

def physical (C : Protocol k n) (F : Operations k n) (t : Log C) : CMatrix (View k) :=
  lines C F t.1 t.2

def trajectory (C : Protocol k n) (F : Operations k n) (b : Bit) (S : Mask) : State C :=
  bell k • ∑ u : Fin k, atom C F u (display (b,S,neither) u)

theorem trajectory_apply (C : Protocol k n) (F : Operations k n) (b : Bit) (S : Mask)
    (u : Fin k) (h : Fin n → Emission k) (l : C.env) (z : View k) :
    trajectory C F b S (u,h,l,z) = bell k * lines C F h l z (display (b,S,neither) u) := by
  simp [trajectory,atom]

theorem trajectory_mem (C : Protocol k n) (G : Base (Wire k) (Emission k) n)
    (b : Bit) (S : Mask) :
    trajectory C G.family b S ∈ sector C (Fin k) (G.before 0) := by
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  exact fun _ _ => atom_mem (fun _ _ => rfl) _ _

def coordinates (C : Protocol k n) :
    Address × RecordSpace C ≃ Space C (Emission k) (Fin k) where
  toFun z := (z.2.2.1,z.2.1.1,z.2.1.2,display z.1 z.2.2.2)
  invFun z := ((z.2.2.2.1,z.2.2.2.2.1),(z.2.1,z.2.2.1),z.1,z.2.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def read (C : Protocol k n) (d : Address) : State C →ₗ[ℂ] Vector C where
  toFun v z := v (coordinates C (d,z))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem split_weight (C : Protocol k n) (v : State C) :
    weight v = ∑ d, weight (read C d v) := by
  rw [← weight_reindex (coordinates C) v,weight_prod]
  rfl

theorem read_bound (C : Protocol k n) (d : Address) (v : State C) :
    weight (read C d v) ≤ weight v := by
  rw [split_weight]
  exact Finset.single_le_sum (f := fun d => weight (read C d v)) (fun _ _ => weight_nonneg _)
    (Finset.mem_univ d)

theorem read_trajectory (C : Protocol k n) (F : Operations k n) (b : Bit)
    (S : Mask) (d : Address) :
    read C d (trajectory C F b S) = piece (physical C F) b S d := by
  funext ⟨⟨h,l⟩,u,v⟩
  exact trajectory_apply C F b S u h l (display d v)

variable [NeZero k]

theorem trajectory_weight (C : Protocol k n) (G : Base (Wire k) (Emission k) n)
    (b : Bit) (S : Mask) : weight (trajectory C G.family b S) = 1 := by
  have hg := Frame.gram_one C G.family G.family G.iso
  have he (u : Fin k) : weight (atom C G.family u (display (b,S,neither) u)) = 1 := by
    apply Complex.ofReal_injective
    rw [← overlap_self,Frame.atom_pair,ite_eq_left rfl,hg]
    simp
  rw [trajectory,Frame.weight_scale,Frame.weight_sum,Frame.bell_norm_sq]
  · simp [he,NeZero.ne k]
  · intro i _ j _ hij
    rw [Frame.atom_pair,ite_eq_right hij]

def Simulates (C : Protocol k n) (D : Positions n) (ε : ℝ) : Prop :=
  ∀ (P : Probability) (A B : Branches k (Emission k)),
    Close (physical C (filling D P A B)) (ideal A B P) ε

def schedule (n : ℕ) : Positions n := Finset.univ.filter fun i => i.val % 2 = 0

theorem protocol {M N d q : ℕ} {ε : ℝ} (hk : 16*k ≤ d)
    {c : SwitchCircuit (.dim d) M N} (hc : c.Simulates ε) (hq : M+N ≤ q) :
    ∃ C : Protocol k (2*q), Simulates C (schedule (2*q)) ε := by
  have he : Fintype.card (Code k) ≤ Fintype.card (Fin d) := by
    simpa [Code,Label,Mask,show 2*2*(2*2) = 16 by decide] using hk
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  let v : Code k := ((neither,neither),0)
  let c' := Paper.Exact.restrictTarget (a := Wire k) (b := .dim d)
    (ReferenceIsometry.ofInjective e e.injective) (QIT.Classical.basisState v) c
  have hs : c'.Simulates ε := Paper.Exact.restrictTarget_simulates (a := Wire k)
    (b := .dim d) (ReferenceIsometry.ofInjective e e.injective) _ hc
  obtain ⟨C,hC⟩ := c'.schedule v hq
  refine ⟨C,?_⟩
  intro P A B
  refine ⟨_,_,?_,ideal_map A B P,hs (A.channel P 0) (B.channel P 1)⟩
  rw [← hC]
  refine Eq.trans ?_ (C.ofKraus_run (filling (schedule (2*q)) P A B))
  congr 1
  funext j
  by_cases h : j.val % 2 = 0 <;>
    simp [filling,schedule,Comb.alternating,h,Branches.channel]

end QuantumSwitch.Accuracy.Lower.Rare
