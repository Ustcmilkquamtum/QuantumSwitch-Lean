import Paper.Lower.Coherent.Capture
import Paper.Lower.Coherent.Change

/-!
# The actual output records after coherent insertion
-/

namespace QuantumSwitch.Paper.Lower.Coherent

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Young
open QuantumSwitch.Young.Bell
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

open Reverse Pattern

variable {N m n : ℕ} {E K R : Type}

namespace Lists

variable (L : Lists N (m+1) (n+1)) (ι : R ↪ E) (d : E)

def output (z : L.Outside K d × Output R m n) : Log N E K × R × R :=
  (L.fill z.1.val (ι ∘ z.2.1.2) (ι ∘ z.2.2.2), z.2.1.1, z.2.2.1)

theorem output_injective : Injective (L.output (K := K) ι d) := by
  rintro ⟨s,⟨i,a⟩,⟨j,b⟩⟩ ⟨t,⟨u,x⟩,⟨v,y⟩⟩ he
  have hw : ((s,a,b) : L.Outside K d × Words (m+1) R × Words (n+1) R) = (t,x,y) :=
    L.fill_injective d (Environment.words ι _) (Environment.words ι _) (congrArg Prod.fst he)
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj hw |>.imp_right Prod.mk.inj
  have hh : ((i,j) : R × R) = (u,v) := congrArg Prod.snd he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
  rfl

theorem output_range (o : Log N E K) (i j : R)
    (hx : ∀ p, ∃ a, o.1 (L.left p) = ι a)
    (hy : ∀ t, ∃ b, o.1 (L.right t) = ι b) :
    (o,i,j) ∈ Set.range (L.output ι d) := by
  choose x h using hx
  choose y k using hy
  have he : o.1 ∘ L.left = ι ∘ x := funext h
  have hf : o.1 ∘ L.right = ι ∘ y := funext k
  refine ⟨(L.outside d o,(i,x),(j,y)),?_⟩
  change (L.fill (L.outside d o).val (ι ∘ x) (ι ∘ y),i,j) = _
  rw [← he,← hf,L.fill_outside]

variable [Fintype R] [DecidableEq E]

def collect (h : PairFamily N E K) (v : Log N E K × R × R) : ℂ :=
  ∑ p, ∑ t, reinsert ι d (L.left p) (L.right t)
    (h (L.left p) (L.right t)) v.1 v.2.1 v.2.2

theorem collect_zero {h : PairFamily N E K} (hu : L.Supported ι d h)
    (v : Log N E K × R × R) (ho : v ∉ Set.range (L.output ι d)) :
    L.collect ι d h v = 0 := by
  rcases v with ⟨o,i,j⟩
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun t _ => ?_
  change reinsert ι d _ _ _ o i j = _
  rw [reinsert]
  split
  · rename_i he
    let z : Log N E K := (pair (L.left p) (L.right t) o.1 d d,o.2)
    have hz : h (L.left p) (L.right t) z = 0 := by
      by_contra hn
      obtain ⟨_,hx,hy⟩ := hu p t z hn
      apply ho
      refine L.output_range ι d o i j ?_ ?_
      · intro r
        by_cases hr : r = p
        · subst r; exact ⟨i,he.1⟩
        simpa only [z,pair_other (L.left.injective.ne hr) (L.sep r t)] using hx r hr
      · intro r
        by_cases hr : r = t
        · subst r; exact ⟨j,he.2⟩
        simpa only [z,pair_other (L.sep p r).symm (L.right.injective.ne hr)] using hy r hr
    exact mul_eq_zero_of_right _ hz
  · rfl

variable [DecidableEq R]

theorem collect_output (h : PairFamily N E K) (z : L.Outside K d × Output R m n) :
    L.collect ι d h (L.output ι d z) =
      bundle (insertions R m n) (encode (L.captured ι d h)) z := by
  rcases z with ⟨s,⟨i,a⟩,⟨j,b⟩⟩
  rw [insert_entries]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  let o := L.fill s.val (ι ∘ a) (ι ∘ b)
  have hp : o.1 (L.left p) = ι (a p) := congrFun (L.fill_left _ _ _) p
  have ht : o.1 (L.right t) = ι (b t) := congrFun (L.fill_right _ _ _) t
  change reinsert ι d _ _ _ o i j = _
  simp only [reinsert,hp,ht,ι.injective.eq_iff]
  rw [show pair (L.left p) (L.right t) o.1 d d = _ from L.reset_fill ι d s.val p t a b]
  rfl

end Lists

end

end QuantumSwitch.Paper.Lower.Coherent
