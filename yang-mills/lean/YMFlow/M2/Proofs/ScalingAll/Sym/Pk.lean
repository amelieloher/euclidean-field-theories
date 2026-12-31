module

public import YMFlow.M2.Proofs.ScalingAll.Sym.Lam
public import YMFlow.M2.Proofs.ScalingAll.Sym.Change
public import YMFlow.M2.Proofs.ScalingAll.SymJ
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Series.Series03

/-!
# `J^*k` is invariant under the point symmetries

`J^*k(f,f') = (2π)⁻⁴ ∫ L_fᴴ k̂ L_{f'}`; the change of variables `q ↦ σq` and the covariance of the
integrand give `s_f s_{f'} J^*k(σf, σf') = J^*k(f,f')`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow Matrix

/-- **`J^*k` in Fourier space**: `J^*k(f,f') = (2π)⁻⁴ ∫ L_fᴴ k̂ L_{f'}`. -/
theorem pk_fourier {p : BlockParams} (hb : 1 ≤ p.b) {c C c' ν' C' : ℝ} (hc : 0 < c) {Km Kmj J : Kern}
    {j : ℕ} {G : (Dir → ℝ) → Matrix Dir Dir ℂ} (hBody : M2.KmAll.Body c' ν' C' Km G)
    (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) {k : Kern} (hTI : k.TransInv) {R : ℝ} (hk : Lib.Series.ColB k R)
    (hrow : ∀ e, Summable fun e' => |k e e'|)
    (hproj : ∀ q, hvec q ≠ 0 → k.symbolK q = piK q * k.symbolK q * piK q) (f f' : Link ℤ) :
    ((pk J k f f' : ℝ) : ℂ) = (((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹ *
      ∫ q in kbox, star (M2.LiftAll.longliftOf p Km Kmj j (unitField f) q) ⬝ᵥ
        (k.symbolK q *ᵥ M2.LiftAll.longliftOf p Km Kmj j (unitField f') q) :=
  pair_fourier hTI hk hrow hproj (summable_col hb hc hB f) (summable_col hb hc hB f')
    (jcore hb hc hBody hB f) (jcore hb hc hBody hB f')

/-- **`J^*k` is invariant under the point symmetries.** -/
theorem pk_symInv {p : BlockParams} (hb : 1 ≤ p.b) {c C c' ν' C' : ℝ} (hc : 0 < c) {Km Kmj J : Kern}
    {j : ℕ} {G : (Dir → ℝ) → Matrix Dir Dir ℂ} (hBody : M2.KmAll.Body c' ν' C' Km G)
    (hB : M2.LiftAll.BodyOf p c C Km Kmj J j) (hT : Km.TransInv) (hS : Km.SymInv)
    (hT' : Kmj.TransInv) (hS' : Kmj.SymInv) {k : Kern} (hTI : k.TransInv) (hkS : k.SymInv) {R : ℝ}
    (hk : Lib.Series.ColB k R) (hrow : ∀ e, Summable fun e' => |k e e'|)
    (hproj : ∀ q, hvec q ≠ 0 → k.symbolK q = piK q * k.symbolK q * piK q) : (pk J k).SymInv := by
  intro σ
  funext f f'
  apply Complex.ofReal_injective
  show ((Lib.LatticeSym.sg σ f * Lib.LatticeSym.sg σ f' * pk J k (Lib.LatticeSym.linkMap σ f) (Lib.LatticeSym.linkMap σ f') : ℝ) : ℂ) = _
  push_cast
  rw [pk_fourier hb hc hBody hB hTI hk hrow hproj (Lib.LatticeSym.linkMap σ f) (Lib.LatticeSym.linkMap σ f'),
    pk_fourier hb hc hBody hB hTI hk hrow hproj f f', ← integral_kbox_ap σ]
  simp only [integrand_cov p hT hS hT' hS' hTI hkS j σ f f']
  rw [integral_const_mul]
  have h1 := Lib.LatticeSym.sg_sq σ f
  have h2 := Lib.LatticeSym.sg_sq σ f'
  set I := ∫ q in kbox, star (M2.LiftAll.longliftOf p Km Kmj j (unitField f) q) ⬝ᵥ
    (k.symbolK q *ᵥ M2.LiftAll.longliftOf p Km Kmj j (unitField f') q)
  have h3 : ((Lib.LatticeSym.sg σ f : ℂ) * Lib.LatticeSym.sg σ f) * ((Lib.LatticeSym.sg σ f' : ℂ) * Lib.LatticeSym.sg σ f') = 1 := by
    exact_mod_cast (by rw [h1, h2, one_mul] : (Lib.LatticeSym.sg σ f * Lib.LatticeSym.sg σ f) * (Lib.LatticeSym.sg σ f' * Lib.LatticeSym.sg σ f') = 1)
  rw [Complex.ofReal_mul]
  linear_combination ((((2 * Real.pi) ^ 4 : ℝ) : ℂ)⁻¹ * I) * h3

end YMFlow.M2.Proofs.ScalingAll
