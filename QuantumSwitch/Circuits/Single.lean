import QuantumSwitch.Circuits.Memory

/-! # Unadorned queries and dummy queries -/

open QIT
noncomputable section
namespace QuantumSwitch.Circuit

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype r] [DecidableEq r]

theorem remove_unit (L : MatrixMap a b) :
    (Channel.reindex (Equiv.prodPUnit b)).map.comp
      ((extend Unit L).comp (Channel.reindex (Equiv.prodPUnit a).symm).map) = L := by
  apply LinearMap.ext
  intro ρ
  ext i j
  simp only [LinearMap.comp_apply, reindex_entry, extend_apply]
  have h : cut ((Channel.reindex (Equiv.prodPUnit a).symm).map ρ) () () = ρ := by
    ext x y
    simp only [cut, Matrix.of_apply, reindex_entry]
    rfl
  change L (cut _ () ()) i j = _
  rw [h]

/-- A call with no private memory. -/
def call (p : S → Ports) (s : S) : Circuit p (p s).input (p s).output {s} :=
  ((once p s (Register.of Unit)).pre (X := (p s).input)
    (Channel.reindex (Equiv.prodPUnit (p s).input).symm)).post (Z := (p s).output)
      (Channel.reindex (Equiv.prodPUnit (p s).output))

@[simp] theorem run_call (s : S) (A : Filling p) : (call p s).run A = A s := by
  rw [call, run_post, run_pre, run_once]
  exact remove_unit _

theorem trace_out_call (L : MatrixMap a b) (h : MatrixMap.IsTracePreserving L)
    (ρ : CMatrix (a × r)) :
    (Channel.traceOutLeft b r).map (extend r L ρ) = QIT.partialTraceA ρ := by
  rw [Channel.traceOutLeft_map]
  ext i j
  change ∑ k, extend r L ρ (k,i) (k,j) = ∑ k, ρ (k,i) (k,j)
  simp only [extend_apply]
  exact h (cut ρ i j)

/-- A product input in the private query wire. -/
def insertDummy (r : Type) [Fintype r] [DecidableEq r] (τ : State a) :
    Channel r (a × r) :=
  ((Channel.replacer (a := Unit) τ).prod (Channel.idChannel r)).comp
    (Channel.reindex (Equiv.punitProd r).symm)

theorem trace_out_dummy (τ : State a) (ρ : CMatrix r) :
    QIT.partialTraceA ((insertDummy r τ).map ρ) = ρ := by
  let L := Channel.replacer (a := Unit) τ
  change (Channel.traceOutLeft a r).map
    (extend r L.map ((Channel.reindex (Equiv.punitProd r).symm).map ρ)) = _
  rw [trace_out_call _ L.tracePreserving]
  ext i j
  simp only [QIT.partialTraceA, reindex_entry]
  simp

theorem dummy_return (τ : State a) (L : MatrixMap a b) (h : MatrixMap.IsTracePreserving L)
    (ρ : CMatrix r) :
    (Channel.traceOutLeft b r).map (extend r L ((insertDummy r τ).map ρ)) = ρ := by
  rw [trace_out_call L h, trace_out_dummy]

end QuantumSwitch.Circuit
