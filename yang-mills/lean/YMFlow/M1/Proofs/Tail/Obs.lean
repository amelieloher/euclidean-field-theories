module

public import YMFlow.M1.Proofs.Tail.Chain
public import YMFlow.M1.Proofs.Tail.Geom
public import YMFlow.M1.Proofs.Tail.FlowMoment
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc27

/-!
# The observables of the chessboard step (helper of Tail, Steps 2-3)

`ψ(s) = min(s², τ s)`, `G_q(V) = exp(κ ψ(|V(q)|))` and `F_q(U) = E[G_q(U_m) | U_0 = U]`, realised as an
integral over `chainFrom m U`. `F_q` is bounded and measurable, depends only on the links of `U` near
`ℓ_m q` (locality), is transported by the lifted symmetries (Statement 5.1(ii)), and for disjoint
neighbourhoods the product of the `F_{Q_x}` is the conditional expectation of the product (independence
given `U_0`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace YMFlow.M1.Tail

open YMFlow

/-- `ψ(s) = min(s², τ s)`. -/
def psi (τ s : ℝ) : ℝ := min (s ^ 2) (τ * s)

theorem psi_nonneg {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) : 0 ≤ psi τ s :=
  le_min (sq_nonneg _) (mul_nonneg hτ hs)

theorem psi_mono {τ s s' : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (h : s ≤ s') : psi τ s ≤ psi τ s' :=
  min_le_min (pow_le_pow_left₀ hs h 2) (mul_le_mul_of_nonneg_left h hτ)

theorem psi_absSU_le {N : ℕ} {τ : ℝ} (V : SU N) : psi τ (absSU V) ≤ 4 := by
  have h0 : 0 ≤ absSU V := Real.sqrt_nonneg _
  have h2 := Lib.Misc.absSU_le_two V
  exact (min_le_left _ _).trans (by nlinarith)

variable {N : ℕ}

/-- `G_q(V) = exp(κ ψ(|V(q)|))`. -/
def gq {L : ℕ+} (κ τ : ℝ) (q : Plaq (Torus L)) (V : Field (Torus L) (SU N)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (κ * psi τ (absSU (hol V q))))

theorem measurable_gq {L : ℕ+} (κ τ : ℝ) (q : Plaq (Torus L)) :
    Measurable (gq (N := N) κ τ q) := by
  apply ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ?_))
  have hp : Measurable fun U : Field (Torus L) (SU N) => absSU (hol U q) := by
    apply Lib.Gaussian.measurable_absSU.comp
    unfold hol
    fun_prop
  exact (hp.pow_const 2).min (measurable_const.mul hp)

theorem gq_le {L : ℕ+} {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) (q : Plaq (Torus L))
    (V : Field (Torus L) (SU N)) : gq κ τ q V ≤ ENNReal.ofReal (Real.exp (κ * 4)) :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (psi_absSU_le _) hκ))

theorem gq_pull {L : ℕ+} (κ τ : ℝ) (q : Plaq (Torus L)) {Θ : Sym (Torus L)} (hΘ : Θ.perm = 1)
    (V : Field (Torus L) (SU N)) : gq κ τ q (Θ.pull V) = gq κ τ (Lib.Misc.qPlaq Θ q) V := by
  unfold gq
  rw [Lib.Misc.absSU_hol_pull hΘ]

theorem psum_eq {L : ℕ+} (τ : ℝ) (V : Field (Torus L) (SU N)) :
    psum τ V = ∑ q : Plaq (Torus L), psi τ (absSU (hol V q)) := rfl

theorem prod_gq_le {L : ℕ+} {κ τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) {ι : Type*} [Fintype ι]
    (Q : ι → Plaq (Torus L)) (hQ : Function.Injective Q) (V : Field (Torus L) (SU N)) :
    ∏ x, gq κ τ (Q x) V ≤ ENNReal.ofReal (Real.exp (κ * psum τ V)) := by
  unfold gq
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hκ))
  rw [psum_eq]
  calc ∑ x, psi τ (absSU (hol V (Q x))) =
        ∑ q ∈ Finset.univ.map ⟨Q, hQ⟩, psi τ (absSU (hol V q)) := by
          rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun q => psi_nonneg hτ (Real.sqrt_nonneg _)

variable {ε : ℝ} {K : Construction N ε} (F : Flow K)

/-- `F_q(U) = E[G_q(U_m) | U_0 = U]`. -/
def fq (m : ℕ) (hm : F.Def m) (κ τ : ℝ) (q : Plaq (Torus (F.side m)))
    (U : Field (Torus (F.side 0)) (SU N)) : ℝ≥0∞ :=
  ∫⁻ y, gq κ τ q (F.chainU m hm y) ∂(F.chainFrom m U)

theorem fq_le {m : ℕ} (hm : F.Def m) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) (q : Plaq (Torus (F.side m)))
    (U : Field (Torus (F.side 0)) (SU N)) : fq F m hm κ τ q U ≤ ENNReal.ofReal (Real.exp (κ * 4)) := by
  calc fq F m hm κ τ q U ≤ ∫⁻ _y, ENNReal.ofReal (Real.exp (κ * 4)) ∂(F.chainFrom m U) :=
        lintegral_mono fun y => gq_le hκ τ q _
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

theorem measurable_fq {m : ℕ} {hm : F.Def m} (hG : _root_.YMFlow.Joint.Given F m hm) (κ τ : ℝ)
    (q : Plaq (Torus (F.side m))) : Measurable (fq F m hm κ τ q) :=
  (Measure.measurable_lintegral ((measurable_gq κ τ q).comp (F.measurable_chainU m hm))).comp
    hG.2.2.2.2.1

theorem fq_eq_kernel {m : ℕ} {hm : F.Def m} (hG : _root_.YMFlow.Joint.Given F m hm) (κ τ : ℝ)
    (q : Plaq (Torus (F.side m))) (U : Field (Torus (F.side 0)) (SU N)) :
    fq F m hm κ τ q U = ∫⁻ V, gq κ τ q V ∂(F.kernelFrom0 m hm U) :=
  (lintegral_kernelFrom0 F hG (measurable_gq κ τ q) U).symm

/-- Locality: `F_q(U)` depends only on the links of `U` within `rad + ℓ_m` of `ℓ_m q`. -/
theorem fq_congr (hloc : _root_.YMFlow.Realise.LocalStmt K) {m : ℕ} {hm : F.Def m}
    (hG : _root_.YMFlow.Joint.Given F m hm) (κ τ : ℝ) (q : Plaq (Torus (F.side m)))
    (S : Set (Pt (Torus (F.side 0))))
    (hS : ∀ z, pdist z (F.attachPt m q.1) ≤ Lib.Misc.rad K m + K.b ^ m → z ∈ S)
    {U U' : Field (Torus (F.side 0)) (SU N)} (hUU' : ∀ e : Link (Torus (F.side 0)), e.1 ∈ S → U e = U' e) :
    fq F m hm κ τ q U' = fq F m hm κ τ q U :=
  lintegral_chainFrom_congr F m S _ ((measurable_gq κ τ q).comp (F.measurable_chainU m hm))
    (fun y y' h => by
      show gq κ τ q (F.chainU m hm y) = gq κ τ q (F.chainU m hm y')
      unfold gq
      rw [hol_chainU_local F hloc hm q S hS y y' h]) (hG.2.1 U) hUU'

/-- Statement 5.1(ii): `F_q(U^{Θ₀}) = F_{Q}(U)` with `Q` the plaquette of `Θ`. -/
theorem fq_pull (hsym : _root_.YMFlow.Realise.SymStmt K) {m : ℕ} {hm : F.Def m}
    (hG : _root_.YMFlow.Joint.Given F m hm) (κ τ : ℝ) (q : Plaq (Torus (F.side m)))
    {Θ : Sym (Torus (F.side m))} (hΘ : Θ.perm = 1) (U : Field (Torus (F.side 0)) (SU N)) :
    fq F m hm κ τ q ((F.symLift0 m hm Θ).pull U) = fq F m hm κ τ (Lib.Misc.qPlaq Θ q) U := by
  rw [fq_eq_kernel F hG, fq_eq_kernel F hG, ← hsym F m hm Θ U,
    lintegral_map (measurable_gq κ τ q) (Lib.Misc.measurable_pull Θ)]
  simp_rw [gq_pull κ τ q hΘ]

/-- Independence given `U_0`: for plaquettes with disjoint neighbourhoods, the product of the
`F_{Q_x}` is at most the conditional expectation of `exp(κ Σ_q ψ)`. -/
theorem prod_fq_le (hloc : _root_.YMFlow.Realise.LocalStmt K) {m : ℕ} {hm : F.Def m}
    (hG : _root_.YMFlow.Joint.Given F m hm) {κ τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) {ι : Type*}
    [Fintype ι] (Q : ι → Plaq (Torus (F.side m)))
    (hdisj : ∀ x x', x ≠ x' → ∀ z, pdist z (F.attachPt m (Q x).1) ≤ Lib.Misc.rad K m + K.b ^ m →
      pdist z (F.attachPt m (Q x').1) ≤ Lib.Misc.rad K m + K.b ^ m → False)
    (U : Field (Torus (F.side 0)) (SU N)) :
    ∏ x, fq F m hm κ τ (Q x) U ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (κ * psum τ (F.chainU m hm y))) ∂(F.chainFrom m U) := by
  have hQ : Function.Injective Q := by
    intro x x' h
    by_contra hne
    refine hdisj x x' hne (F.attachPt m (Q x).1) ?_ ?_
    · rw [Lib.LatticeSym.pdist_self]; exact Nat.zero_le _
    · rw [h, Lib.LatticeSym.pdist_self]; exact Nat.zero_le _
  unfold fq
  rw [← lintegral_prod_chainFrom F m U (hG.2.1 U)
    (fun x => {z | pdist z (F.attachPt m (Q x).1) ≤ Lib.Misc.rad K m + K.b ^ m})
    (fun x y => gq κ τ (Q x) (F.chainU m hm y))
    (fun x => (measurable_gq κ τ (Q x)).comp (F.measurable_chainU m hm))
    (fun x y y' h => by
      show gq κ τ (Q x) (F.chainU m hm y) = gq κ τ (Q x) (F.chainU m hm y')
      unfold gq
      rw [hol_chainU_local F hloc hm (Q x) _ (fun z hz => hz) y y' h]) Finset.univ
    (fun a _ b _ hab => Set.disjoint_left.2 fun z hz hz' => hdisj a b hab z hz hz')]
  exact lintegral_mono fun y => prod_gq_le hκ hτ Q hQ _

end YMFlow.M1.Tail
