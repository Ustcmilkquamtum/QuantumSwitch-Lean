import QuantumSwitch.Channels.Compose

/-!
# Physical use of a bipartite program

The state is prepared before either call. A known retrieval channel consumes
the first half on the early input. The second half stays in private memory
during the intervention and is consumed only when the second input arrives.
The intervention has access to the entire early output, including any
environment register.
-/

namespace QuantumSwitch.Program

open QIT

noncomputable section

variable {T W H R P : Type} [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
  [Fintype H] [DecidableEq H] [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]

/-- Swap the two right wires, preserving the external register. -/
def exchangeRight (X H R : Type) : ((X × H) × R) ≃ ((X × R) × H) where
  toFun | ((x,h),r) => ((x,r),h)
  invFun | ((x,r),h) => ((x,h),r)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The second program register H is hidden from the intervening tester. -/
def between (H : Type) [Fintype H] [DecidableEq H] (M : Channel (W × R) (T × P)) :
    Channel ((W × H) × R) ((T × H) × P) :=
  (Channel.reindex (exchangeRight T P H)).comp
    ((M.prod (Channel.idChannel H)).comp (Channel.reindex (exchangeRight W H R)))

/-- Introduce the trivial input wire for the program preparation. -/
def prepare (T : Type) [Fintype T] [DecidableEq T] : Channel T (Unit × T) :=
  Channel.reindex (Equiv.punitProd T).symm

/-- Put the data input and the first half of the program next to each other. -/
def order (T H : Type) : ((H × H) × T) ≃ ((T × H) × H) where
  toFun | ((h,k),t) => ((t,h),k)
  invFun | ((t,h),k) => ((h,k),t)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Run the first retrieval and retain the late program. -/
def deliver (retrieve : Channel (T × H) W) : Channel ((H × H) × T) (W × H) :=
  (retrieve.prod (Channel.idChannel H)).comp (Channel.reindex (order T H))

/-- The only unspecified slot in the early implementation is a state
preparation on the two halves of the program. -/
def first (program : Channel Unit (H × H)) (retrieve : Channel (T × H) W) :
    Channel T (W × H) :=
  (deliver retrieve).comp ((program.prod (Channel.idChannel T)).comp (prepare T))

theorem first_decomposition (program : Channel Unit (H × H)) (retrieve : Channel (T × H) W) :
    first program retrieve =
      (deliver retrieve).comp ((program.prod (Channel.idChannel T)).comp (prepare T)) := rfl

/-- The tester acts once, after the early retrieval and before the late one. -/
def joint (program : Channel Unit (H × H)) (retrieve : Channel (T × H) W)
    (M : Channel (W × R) (T × P)) : Channel (T × R) (W × P) :=
  (retrieve.prod (Channel.idChannel P)).comp
    ((between H M).comp ((first program retrieve).prod (Channel.idChannel R)))

end

end QuantumSwitch.Program
