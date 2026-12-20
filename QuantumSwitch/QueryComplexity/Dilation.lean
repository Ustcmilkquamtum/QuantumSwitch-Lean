import QuantumSwitch.QueryComplexity.Provider
import QuantumSwitch.Stinespring.Haar

/-!
# The canonical D task and comparison (5) of the Accuracy Note

The fixed environment basis is T × T. Its size is d², independently of
the rank of the particular input channel. A single hidden draw from the
canonical Haar law is shared by the two calls.
-/

open QIT
noncomputable section
namespace QuantumSwitch

abbrev canonical (T : Register) [Nonempty T] : LawFamily T (T.tensor T) :=
  fun A => DilationLaw.canonicalHaar A

def D (T : Register) [Nonempty T] (ε : ℝ) : ℕ∞ :=
  costFor T (T.tensor T) (canonical T) ε

theorem Qone_le_D_add_one (T : Register) [Nonempty T] (ε : ℝ) :
    Qone T ε ≤ D T ε + 1 :=
  Qone_le_costFor_add_one (T := T) (E := T.tensor T) (canonical T) ε

theorem exchange_bound (T : Register) [Nonempty T] (ε : ℝ) :
    Q T ε ≤ Qone T ε ∧ Qone T ε ≤ D T ε + 1 :=
  ⟨Q_le_Qone T ε, Qone_le_D_add_one T ε⟩

theorem costFor_antitone {T E : Register} (μ : LawFamily T E) {ε δ : ℝ} (h : ε ≤ δ) :
    costFor T E μ δ ≤ costFor T E μ ε := by
  apply minimumCost_mono
  rintro q ⟨c,hc⟩
  exact ⟨c,fun A R P M S _ _ ρ => (hc A R P M S ρ).trans h⟩

theorem D_antitone (T : Register) [Nonempty T] {ε δ : ℝ} (h : ε ≤ δ) :
    D T δ ≤ D T ε :=
  costFor_antitone (T := T) (E := T.tensor T) (canonical T) h

end QuantumSwitch
