import QuantumSwitch.Stinespring.ProgramProduct

/-!
# Linearity in the entire joint program

We keep the tester, the external reference, and the input fixed. The final
matrix is a linear function of the bipartite program matrix. Working with this
map allows all program decompositions to be used inside Bochner integrals.
-/

namespace QuantumSwitch.Program

open QIT Matrix Wires

noncomputable section

variable {T W H R P S : Type} [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]
  [Fintype S] [DecidableEq S]

/-- Place a fixed matrix on the right. -/
def tensorRight (H : Type) [Fintype H] [DecidableEq H] (X : CMatrix T) :
    MatrixMap H (H × T) where
  toFun Z := Matrix.kronecker Z X
  map_add' Z Z' := Matrix.add_kronecker Z Z' X
  map_smul' c Z := Matrix.smul_kronecker c Z X

/-- Extend a program-linear computation through a spectator. -/
def liftReadout (F : CMatrix T → MatrixMap H W) (X : CMatrix (T × R)) :
    MatrixMap H (W × R) where
  toFun Z := Matrix.of fun p q => F (block X p.2 q.2) Z p.1 q.1
  map_add' Z Z' := by
    ext p q
    simp
  map_smul' c Z := by
    ext p q
    simp

theorem liftReadout_apply (F : CMatrix T → MatrixMap H W) (Z : CMatrix H)
    (Φ : Channel T W) (h : ∀ X, F X Z = Φ.map X) (X : CMatrix (T × R)) :
    liftReadout F X Z = (Φ.prod (Channel.idChannel R)).map X := by
  ext ⟨w,r⟩ ⟨v,s⟩
  rw [prod_id_entry, ← h]
  rfl

variable (retrieve : Channel (T × H) W) (M : Channel (W × R) (T × P))

def earlyReadout (X : CMatrix T) : MatrixMap (H × H) (W × H) :=
  (deliver retrieve).map.comp (tensorRight (H × H) X)

theorem earlyReadout_apply (p : Channel Unit (H × H)) (X : CMatrix T) :
    earlyReadout retrieve X (p.map 1) = (first p retrieve).map X := by
  rw [first, Wires.comp_map, prepare_prod_map]
  rfl

def bothReadout (X : CMatrix (T × R)) : MatrixMap (H × H) (W × P) :=
  (retrieve.prod (Channel.idChannel P)).map.comp
    ((between H M).map.comp (liftReadout (earlyReadout retrieve) X))

theorem bothReadout_apply (p : Channel Unit (H × H)) (X : CMatrix (T × R)) :
    bothReadout retrieve M X (p.map 1) = (joint p retrieve M).map X := by
  rw [bothReadout, LinearMap.comp_apply, LinearMap.comp_apply,
    liftReadout_apply _ _ _ (earlyReadout_apply retrieve p)]
  rfl

/-- The complete output of the test as a linear function of the resource. -/
def readout (ρ : State ((T × R) × S)) : MatrixMap (H × H) ((W × P) × S) :=
  liftReadout (bothReadout retrieve M) ρ.matrix

theorem readout_apply (p : Channel Unit (H × H)) (ρ : State ((T × R) × S)) :
    readout retrieve M ρ (p.map 1) =
      (((joint p retrieve M).prod (Channel.idChannel S)).applyState ρ).matrix :=
  liftReadout_apply _ _ _ (bothReadout_apply retrieve M p) _

/-- The same formula at any product member of a hidden ensemble. -/
theorem readout_product (σ τ : State H) (ρ : State ((T × R) × S)) :
    readout retrieve M ρ (σ.prod τ).matrix =
      (((((decode retrieve τ).prod (Channel.idChannel P)).comp
        (M.comp ((decode retrieve σ).prod (Channel.idChannel R)))).prod
          (Channel.idChannel S)).applyState ρ).matrix := by
  have h := readout_apply retrieve M (stock (σ.prod τ)) ρ
  rw [stock_unit, joint_product _ _ _ σ τ (stock_unit _)] at h
  exact h

end

end QuantumSwitch.Program
