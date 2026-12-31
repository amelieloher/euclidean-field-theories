module

public import Phi44Eps.Proofs.S1314.Sources.Euler
public import Phi44Eps.Proofs.S9.LogZ.Kernel
import Phi44Eps.Proofs.S1314.Sources.Laws
import Phi44Eps.Proofs.S1314.Sources.MassFormula
import Phi44Eps.Proofs.S1314.Sources.MassLimit
import Phi44Eps.Proofs.S1314.Sources.Symmetries
import Phi44Eps.Proofs.S9.LogZ.Jet
import Mathlib.Tactic.Linarith

/-!
# The derivative of `log Z_R` in the bare mass, as a function of the source

Paper `paper/phi44eps.tex`, lines 5163, 5381 and 5404. One formula for `g < ∞` and for the Ising model: `massJet = A · E_h[½⟨φ,Pφ⟩] + B · E_h[⟨h,φ⟩]` through the derivatives in the source, with
`P = δ₀`, `A = 1`, `B = 0` for `g < ∞`, and `P = -(A + D_R)`, `A = b⁻¹`, `B = (2b)⁻¹`, `b = -λ` for `g = ∞` (`massJet_eq`). The function is even and invariant under translations, since `log Z_R` is for all masses near `λ`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} {n : ℕ} {q : Fin n → Field} {h : Field}

/-- The kernel in the formula of `massJet`. -/
@[expose] noncomputable def massKernel (ε : ℝ) (g : ℝ≥0∞) (R : ℝ) : Site → ℝ :=
  open Classical in if g = ⊤ then interactionKernel ε 0 (cutKernel ε R) else Pi.single 0 1

/-- The factor of the quadratic form in the formula of `massJet`. -/
@[expose] noncomputable def massA (g : ℝ≥0∞) (lam : ℝ) : ℝ := open Classical in if g = ⊤ then (-lam)⁻¹ else 1

/-- The factor of `⟨h,φ⟩` in the formula of `massJet`. -/
@[expose] noncomputable def massB (g : ℝ≥0∞) (lam : ℝ) : ℝ := open Classical in if g = ⊤ then (2 * -lam)⁻¹ else 0

theorem hasDerivAt_logZ (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 1 ≤ R) (hχ : cutSusceptibility ε g lam R < ⊤) (hh : IsSource h) (hn : 1 ≤ n) (hq : ∀ i, (q i).support.Finite) :
    HasDerivAt (fun s => logZJet ε g s R n h q) (-(massA g lam * pairJet (massKernel ε g R) (cutLaw ε g lam R) n h q + massB g lam * eulerJet (logJet (cutLaw ε g lam R)) n h q)) lam := by
  by_cases hg : g = ⊤
  · subst hg
    refine (hasDerivAt_logZ_ising hε (neg_pos.1 (hgb.2 rfl)) hR hχ hh hn hq).congr_deriv ?_
    simp only [massSide, massA, massB, massKernel, ite_true, eulerJet_eq, pairJet, pairTerm, logJet]
    ring
  · refine (hasDerivAt_logZ_finite hε hg hgb (one_pos.trans_le hR) hχ hh hn hq).congr_deriv ?_
    simp only [massSide, massA, massB, massKernel, hg, ite_false, pairJet, pairTerm, unitKernel]
    ring

/-- **The formula of `massJet`.** -/
theorem massJet_eq (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 1 ≤ R) (hχ : cutSusceptibility ε g lam R < ⊤) (hh : IsSource h) (hn : 1 ≤ n) (hq : ∀ i, (q i).support.Finite) :
    massJet ε g lam R n h q = massA g lam * pairJet (massKernel ε g R) (cutLaw ε g lam R) n h q + massB g lam * eulerJet (logJet (cutLaw ε g lam R)) n h q := by
  rw [massJet, (hasDerivAt_logZ hε hgb hR hχ hh hn hq).deriv, neg_neg]

/-! ### Symmetries -/

private theorem eventually_finite (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : ∀ᶠ s in 𝓝 lam, IsFerroParam g (-s) ∧ cutSusceptibility ε g s R < ⊤ := by
  obtain ⟨u, v, huv, _, _, _, _, H⟩ := exists_lam_interval hε hgb hR hχ
  filter_upwards [Ioo_mem_nhds huv.1 huv.2] with s hs
  exact ⟨(H s ⟨hs.1.le, hs.2.le⟩).2.1, (H s ⟨hs.1.le, hs.2.le⟩).1⟩

theorem massJet_symm (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hn : 1 ≤ n) (hh : IsSource h) (hq : ∀ i, (q i).support.Finite) (σ : Equiv.Perm (Fin n)) :
    massJet ε g lam R n h (q ∘ σ) = massJet ε g lam R n h q := by
  refine congrArg Neg.neg (EventuallyEq.deriv_eq ?_)
  filter_upwards [eventually_finite hε hgb hR hχ] with s hs
  exact (logZIsLocalJet ε hε g s R hs.1 hR hs.2).2.1.symm n hn h hh q hq σ

theorem isEvenJet_massJet (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : IsEvenJet (massJet ε g lam R) := fun l hl h hh q hq => by
  have key : (fun s => logZJet ε g s R l (-h) q) =ᶠ[𝓝 lam] fun s => (-1) ^ l * logZJet ε g s R l h q := by
    filter_upwards [eventually_finite hε hgb hR hχ] with s hs
    have hh' : IsSource (-h) := by
      obtain ⟨a, ha⟩ := hh
      exact ⟨a, fun x => by simpa using ha x⟩
    have e1 (k : Field) : moveField (-1) (Equiv.refl Site) k = -k := by
      funext x
      simp [moveField]
    have h1 := linearDir_smul (F := fun q => logZJet ε g s R l (-h) q) ((logZIsLocalJet ε hε g s R hs.1 hR hs.2).2.1.linear l hl _ hh') (-1) hq
    have h2 := logZDeriv_move (cutLaw_neg hε hs.1 hR hs.2) (by norm_num) hh hq
    simp only [neg_smul, one_smul] at h1
    simp only [e1] at h2
    have h3 : ((-1 : ℝ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
    change logZDeriv (cutLaw ε g s R (-h)) (fun i => -q i) = _ at h1
    rw [h2] at h1
    change logZJet ε g s R l h q = _ at h1
    rw [h1, ← mul_assoc, h3, one_mul]
  rw [massJet, key.deriv_eq, deriv_const_mul_field, massJet]
  ring

theorem isInvariantJet_massJet (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : IsInvariantJet (massJet ε g lam R) := fun a l _ h hh q hq => by
  refine congrArg Neg.neg (EventuallyEq.deriv_eq ?_)
  filter_upwards [eventually_finite hε hgb hR hχ] with s hs
  have e1 (k : Field) : moveField 1 (Equiv.subRight a) k = fun x => k (x - a) := by
    funext x
    simp [moveField]
  have h2 := logZDeriv_move (cutLaw_translate hε hs.1 hR hs.2 a) (by norm_num) hh hq
  simp only [e1] at h2
  exact h2

end Phi44Eps.Proofs.SourceFlow
