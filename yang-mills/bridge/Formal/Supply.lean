import FixedResponse
import Physical
import Entries

/-!
From a Wilson supply to a theorem about the weak inverse. Delaying the
start of any stage places the measured error within its budget. The
delay is paid once for all periods, bare depths and measured targets.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS

open Filter Lattice RG RG.Supply RG.Shoot
open scoped Topology

variable {G : Gauge} {p : Sheet G} {L : Side} {w : Rolls p}
  {T : Protection w} {W : Delays T}

def Supplied (p : Sheet G) : Prop :=
  p.first = 4 ∧ p.kernel.penalty = 1 ∧ ∃ B : ℕ,
    ∀ L : Side, B ≤ L.val → Odd L.val →
      ∃ F : PrefixFamily p L, ∀ b, Flux.Delayed (F.levels b)

theorem delayed_of_paid (hG : G.Simple)
    (late : ∀ j, max (Flux.chargeRate (p.profile j))
      (Flux.chargeRate (p.profile p.first)) ≤ W.betaEntry j)
    (F : PrefixFamily p L)
    (paid : ∀ b i, W.betaEntry ((F.levels b).clock.J (i+1)) ≤ H (F.levels b) i) :
    ∀ b, Flux.Delayed (F.levels b) := by
  intro b i
  cases i with
  | zero =>
    rw [F.params b 0 (Nat.zero_le _)]
    exact (le_max_right ..).trans ((late _).trans (paid b 0))
  | succ i =>
    unfold Levels.params Calendar.params
    rw [F.stage]
    exact (le_max_left ..).trans (((late _).trans (paid b i)).trans
      ((h_mono _ hG) (Nat.lt_succ_self i)).le)

namespace SU

/-- All conclusions use the same group, slope, first stage and kernel.
The varying schedule works at all accuracies. On the fixed-ratio
prefixes the tolerance precedes the choice of ratio. The optional
second-order conclusion takes two additional estimates as arguments. -/
def HSFlow (n : ℕ) : Prop :=
  ∃ p : Sheet (group n), Supplied p ∧
    (group n).slopeConstant = 11*((n:ℝ)+2)^2/(12*Real.pi^2) ∧
    (∃ (M : ℕ) (a : Levels (group n)) (R : Recipe a),
      a.clock.kernel = p.kernel ∧ (∀ v, (a.S.period v).val = 4*(M+v+1)) ∧
      (∀ N v, R.Issues N v) ∧ (∀ᶠ i in atTop, Flux.Accurate R i) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop, ∀ v N k (T : Trail a v),
        Competes R v N k T → k ≤ i → i < N →
          Flux.GoodStep a ε i (Flux.Z T i) (Flux.Z T (i+1))) ∧
      Flux.PrescribedStart R ∧ Flux.FixedTarget R) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 → ∃ B : ℕ, ∀ L : Side, B ≤ L.val → Odd L.val →
      ∃ F : PrefixFamily p L, Flux.StartAt F ε ∧ Flux.EndAt F ε ∧
        ∀ (c : Calibration) (K : ℝ) (s : ℕ), F.Estimates c (ratio n) K s →
          ∃ C : ℝ, 1 ≤ C ∧ ∃ m t : ℕ, m ≤ t ∧ ∀ᶠ β : ℝ in atTop, Window F c C m t β

theorem assemble {n : ℕ} (h : ∃ p : Sheet (group n), Supplied p) : HSFlow n := by
  haveI := connected n
  have hG := simple n
  obtain ⟨p,hp⟩ := h
  obtain ⟨M,hM⟩ := hp.2.2
  refine ⟨p,hp,slope n,?_,?_⟩
  · let L : Side := ⟨2*M+1,by omega⟩
    obtain ⟨F,hd⟩ := hM L (by change M ≤ 2*M+1; omega) ⟨M,rfl⟩
    have H := Flux.accurate (F.R 0) (hd 0)
    exact ⟨F.M,F.levels 0,F.R 0,F.kernel 0,F.periods 0,F.ready 0,H,
      fun _ he => Flux.every_step hG H he, Flux.prescribed_start hG (F.ready 0) H,
      Flux.fixed_target hG (F.paid 0) (F.ready 0) H⟩
  intro ε he he'
  obtain ⟨Q,hQ⟩ := cheap_ratio p hG he
  refine ⟨max M Q,fun L hL hodd => ?_⟩
  obtain ⟨F,hd⟩ := hM L ((le_max_left ..).trans hL) hodd
  obtain ⟨start,finish⟩ := Flux.fixed_flow F hd he he' (hQ L ((le_max_right ..).trans hL))
  exact ⟨F,start,finish,fun _ _ _ => weak_flow⟩

end SU

#print axioms delayed_of_paid
#print axioms SU.assemble

end YM.HS
