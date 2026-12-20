import QuantumSwitch.Stinespring.Program
import QuantumSwitch.Channels.WireMaps

/-!
# Two independently consumable halves of a program

At fixed hidden parameters, a product resource implements two retrieval
channels with no remaining correlations from the program. This is proved as an
identity of channels. The intervention can jointly process the entire first
output and a memory entangled with the original input.
-/

namespace QuantumSwitch.Program

open QIT Matrix Wires

noncomputable section

variable {T W H R P : Type} [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]

theorem prepare_map (X : CMatrix T) :
    (prepare T).map X = Matrix.kronecker (1 : CMatrix Unit) X := by
  rw [prepare, reindex_map]
  ext ⟨⟨⟩,t⟩ ⟨⟨⟩,s⟩
  simp [Matrix.kronecker]

theorem prepare_prod_map (p : Channel Unit H) (X : CMatrix T) :
    ((p.prod (Channel.idChannel T)).comp (prepare T)).map X =
      Matrix.kronecker (p.map 1) X := by
  rw [Wires.comp_map, prepare_map, prod_id_map]

/-- Attach an arbitrary mixed program to a data wire. -/
def append (T : Type) [Fintype T] [DecidableEq T] (σ : State H) : Channel T (T × H) :=
  (Channel.reindex (Equiv.prodComm H T)).comp
    (((stock σ).prod (Channel.idChannel T)).comp (prepare T))

theorem append_map (σ : State H) (X : CMatrix T) :
    (append T σ).map X = Matrix.kronecker X σ.matrix := by
  rw [append, Wires.comp_map, prepare_prod_map, stock_unit, reindex_map]
  ext ⟨t,i⟩ ⟨s,j⟩
  simp [Matrix.kronecker, mul_comm]

/-- The channel induced by one copy of a resource. -/
def decode (retrieve : Channel (T × H) W) (σ : State H) : Channel T W :=
  retrieve.comp (append T σ)

theorem decode_map (retrieve : Channel (T × H) W) (σ : State H) (X : CMatrix T) :
    (decode retrieve σ).map X = retrieve.map (Matrix.kronecker X σ.matrix) := by
  rw [decode, Wires.comp_map, append_map]

theorem ordered_product (σ τ : State H) (X : CMatrix T) :
    (Channel.reindex (order T H)).map (Matrix.kronecker (σ.prod τ).matrix X) =
      Matrix.kronecker (Matrix.kronecker X σ.matrix) τ.matrix := by
  rw [reindex_map]
  ext ⟨⟨t,i⟩,k⟩ ⟨⟨s,j⟩,l⟩
  change σ.matrix i j * τ.matrix k l * X t s = X t s * σ.matrix i j * τ.matrix k l
  ring

/-- The late resource is intact after early retrieval. -/
theorem first_product (program : Channel Unit (H × H)) (retrieve : Channel (T × H) W)
    (σ τ : State H) (hp : program.map 1 = (σ.prod τ).matrix) (X : CMatrix T) :
    (first program retrieve).map X =
      Matrix.kronecker ((decode retrieve σ).map X) τ.matrix := by
  rw [first, Wires.comp_map, prepare_prod_map, hp, deliver, Wires.comp_map, ordered_product,
    prod_id_map, decode_map]

/-- Insert a private memory between the system and the tester's memory. -/
def carry (X : CMatrix (W × R)) (τ : State H) : CMatrix ((W × H) × R) :=
  Matrix.of fun u v => X (u.1.1,u.2) (v.1.1,v.2) * τ.matrix u.1.2 v.1.2

omit [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R] in
theorem carry_entry (X : CMatrix (W × R)) (τ : State H) (w w' : W) (i j : H) (r s : R) :
    carry X τ ((w,i),r) ((w',j),s) = X (w,r) (w',s) * τ.matrix i j := rfl

theorem first_product_memory (program : Channel Unit (H × H)) (retrieve : Channel (T × H) W)
    (σ τ : State H) (hp : program.map 1 = (σ.prod τ).matrix) (X : CMatrix (T × R)) :
    ((first program retrieve).prod (Channel.idChannel R)).map X =
      carry (((decode retrieve σ).prod (Channel.idChannel R)).map X) τ := by
  ext ⟨⟨w,i⟩,r⟩ ⟨⟨w',j⟩,s⟩
  rw [carry_entry, prod_id_entry, first_product program retrieve σ τ hp, prod_id_entry]
  rfl

theorem exchange_carry (X : CMatrix (W × R)) (τ : State H) :
    (Channel.reindex (exchangeRight W H R)).map (carry X τ) =
      Matrix.kronecker X τ.matrix := by
  rw [reindex_map]
  rfl

theorem exchange_prod (X : CMatrix (W × R)) (τ : State H) :
    (Channel.reindex (exchangeRight W R H)).map (Matrix.kronecker X τ.matrix) =
      carry X τ := by
  rw [reindex_map]
  rfl

/-- Even an arbitrary intervention cannot modify the second half. -/
theorem between_carry (M : Channel (W × R) (T × P)) (X : CMatrix (W × R)) (τ : State H) :
    (between H M).map (carry X τ) = carry (M.map X) τ := by
  rw [between, Wires.comp_map, Wires.comp_map, exchange_carry, prod_id_map, exchange_prod]

theorem retrieve_carry (retrieve : Channel (T × H) W) (X : CMatrix (T × P)) (τ : State H) :
    (retrieve.prod (Channel.idChannel P)).map (carry X τ) =
      ((decode retrieve τ).prod (Channel.idChannel P)).map X := by
  ext ⟨w,p⟩ ⟨w',q⟩
  rw [prod_id_entry, prod_id_entry, decode_map]
  rfl

/-- The programmed implementation equals a sequential use of the two
corresponding channels, on all inputs and for all interventions. -/
theorem joint_product (program : Channel Unit (H × H)) (retrieve : Channel (T × H) W)
    (M : Channel (W × R) (T × P)) (σ τ : State H)
    (hp : program.map 1 = (σ.prod τ).matrix) :
    joint program retrieve M =
      ((decode retrieve τ).prod (Channel.idChannel P)).comp
        (M.comp ((decode retrieve σ).prod (Channel.idChannel R))) := by
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  rw [joint, Wires.comp_map, Wires.comp_map, first_product_memory program retrieve σ τ hp,
    between_carry, retrieve_carry]
  rfl

end

end QuantumSwitch.Program
