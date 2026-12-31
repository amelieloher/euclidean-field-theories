module

public import YMFlow.M2.Proofs.Omission.Transport
public import YMFlow.M2.Proofs.Omission.Omitted
public import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.Resolvent.Resolvent04
import YMFlow.Lib.Taylor.Taylor09

/-!
# x.omission, part `Difference` (04:30)

`S_m - S̄_m = (384 L⁴)⁻¹ Σ_{(t,σ)} Σ_{X omitted} E_X ∘ Θ_{(t,σ)}` (M1 `S_sub_Sbar`); each term is bounded
through `norm_deriv_pull_le` by the block norms of `E_X` at `Θ.pull U`, the weight changes by at most
`2^D`, and the reindexed sums are the sums `eTermSum` of the omitted terms, bounded by `Omitted`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Omission

open YMFlow YMFlow.M2
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

/-- The block norms of `S_m - S̄_m` by those of the omitted terms at the transformed fields. -/
theorem grpCoef_Gfun_le {j : ℕ} (hj6 : j ≤ 6) (U : Field (Torus L) (SU N))
    (es : Fin j → Link (Torus L)) :
    grpCoef (Lib.OneStep.Gfun d) Finset.univ U es ≤ ENNReal.ofReal (Lib.OneStep.fac L) *
      ∑ q ∈ (Finset.univ : Finset (Pt (Torus L) × PointSym)) ×ˢ Lib.OneStep.Om L α,
        grpCoef (d.E q.2) q.2 ((Lib.OneStep.Th L q.1).pull U) (fun i => (lkEquiv (Lib.OneStep.Th L q.1)).symm (es i)) := by
  classical
  set s : Finset ((Pt (Torus L) × PointSym) × Finset (Link (Torus L))) :=
    Finset.univ ×ˢ Lib.OneStep.Om L α with hs
  have hg : ∀ q ∈ s, ContDiffAt ℝ j
      (chart (fun V => d.E q.2 ((Lib.OneStep.Th L q.1).pull V)) Finset.univ U) 0 := by
    intro q _
    have hdep := d.E_dep q.2
    have := Lib.Resolvent.isCk_restrict (Finset.subset_univ _) (Lib.Taylor.dependsOn_pull' (Lib.OneStep.Th L q.1) hdep)
      (Lib.Taylor.isCk_pull' (Lib.OneStep.Th L q.1) hdep (d.E_smooth q.2))
    exact Lib.Taylor.contDiffAt_nat_of_isCk (k := 6) this U hj6
  have h1 := Lib.Taylor.derivX_avg_eq s (fun q V => d.E q.2 ((Lib.OneStep.Th L q.1).pull V)) (Lib.OneStep.fac L) Finset.univ U j hg
  conv_lhs => unfold grpCoef
  refine iSup_le fun h => iSup_le fun Ys => iSup_le fun hY => ?_
  have h2 : derivX (Lib.OneStep.Gfun d) Finset.univ U j
      (fun i => Pi.single (⟨es i, h i⟩ : (Finset.univ : Finset (Link (Torus L)))) (Ys i)) =
      Lib.OneStep.fac L * ∑ q ∈ s, derivX (fun V => d.E q.2 ((Lib.OneStep.Th L q.1).pull V)) Finset.univ U j
        (fun i => Pi.single (⟨es i, h i⟩ : (Finset.univ : Finset (Link (Torus L)))) (Ys i)) := by
    have : Lib.OneStep.Gfun d = fun V => Lib.OneStep.fac L * ∑ q ∈ s, d.E q.2 ((Lib.OneStep.Th L q.1).pull V) := rfl
    rw [this, h1]
    simp
  rw [h2, nnnorm_mul]
  push_cast
  rw [Lib.OneStep.ofReal_fac_eq]
  gcongr
  refine (ENNReal.coe_le_coe.2 (nnnorm_sum_le _ _)).trans ?_
  rw [ENNReal.ofNNReal_finsetSum]
  exact Finset.sum_le_sum fun q _ => norm_deriv_pull_le d (Lib.OneStep.Th L q.1) q.2 hj6 es h Ys hY U

end

/-- The weight changes by at most `2^D` under `(lkS Θ)⁻¹`, and the sum is reindexed. -/
theorem reindex_le (Θ : Sym (Torus L)) {j' : ℕ} (G : (Fin (j' + 1) → Link (Torus L)) → ℝ≥0∞)
    (e : Link (Torus L)) {D : ℝ} (hD : 0 ≤ D) :
    ∑ es : Fin j' → Link (Torus L),
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es : Fin (j' + 1) → Link (Torus L)) : ℝ)) ^ D) *
        G (fun i => (lkEquiv Θ).symm ((Fin.cons e es : Fin (j' + 1) → Link (Torus L)) i)) ≤
      ENNReal.ofReal (2 ^ D) * ∑ fs : Fin j' → Link (Torus L),
        ENNReal.ofReal ((1 + (tupleDiam
          (Fin.cons ((lkEquiv Θ).symm e) fs : Fin (j' + 1) → Link (Torus L)) : ℝ)) ^ D) *
          G (Fin.cons ((lkEquiv Θ).symm e) fs) := by
  set ψ := (lkEquiv Θ).symm
  set W : (Fin (j' + 1) → Link (Torus L)) → ℝ≥0∞ :=
    fun v => ENNReal.ofReal ((1 + (tupleDiam v : ℝ)) ^ D)
  have hw : ∀ v : Fin (j' + 1) → Link (Torus L), W v ≤ ENNReal.ofReal (2 ^ D) * W (fun i => ψ (v i)) := by
    intro v
    simp only [W]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (tupleDiam v : ℝ) ≤ (tupleDiam (fun i => ψ (v i)) : ℝ) + 1 := by
      exact_mod_cast tupleDiam_le_symm Θ v
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hD
  have hcons : ∀ es : Fin j' → Link (Torus L),
      (fun i => ψ ((Fin.cons e es : Fin (j' + 1) → Link (Torus L)) i)) =
        (Fin.cons (ψ e) (fun i => ψ (es i)) : Fin (j' + 1) → Link (Torus L)) := by
    intro es
    funext i
    refine Fin.cases rfl (fun i => rfl) i
  calc _ ≤ ∑ es : Fin j' → Link (Torus L), ENNReal.ofReal (2 ^ D) *
        (W (Fin.cons (ψ e) (fun i => ψ (es i))) * G (Fin.cons (ψ e) (fun i => ψ (es i)))) := by
        refine Finset.sum_le_sum fun es _ => ?_
        rw [← mul_assoc, ← hcons es]
        exact mul_le_mul_left (hw _) _
    _ = ENNReal.ofReal (2 ^ D) * ∑ es : Fin j' → Link (Torus L),
        W (Fin.cons (ψ e) (fun i => ψ (es i))) * G (Fin.cons (ψ e) (fun i => ψ (es i))) := by
        rw [Finset.mul_sum]
    _ = _ := by
        congr 1
        exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => ψ) _ _ fun es => rfl

/-- The sums of the omitted terms over `Om` are the sums `eTermSum` of `Omitted`. -/
theorem om_sum_eq {ε : ℝ} {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m)
    (V : Field (Torus (F.side m)) (SU N)) (f : Link (Torus (F.side m))) (D : ℝ) (j' : ℕ) :
    ∑ X ∈ Lib.OneStep.Om (F.side m) (F.βs m), ∑ fs : Fin j' → Link (Torus (F.side m)),
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons f fs : Fin (j' + 1) → Link (Torus (F.side m))) : ℝ)) ^ D) *
        grpCoef ((F.adm m hm).E X) X V (Fin.cons f fs : Fin (j' + 1) → Link (Torus (F.side m))) =
      eTermSum F m hm (fun X => ¬ F.Retained m X) V f D j' := by
  unfold eTermSum Lib.OneStep.Om
  simp only [tsum_fintype]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun X _ => ?_
  have hR : F.Retained m X ↔ Lib.OneStep.Ret (F.side m) (F.βs m) X := Iff.rfl
  by_cases hr : Lib.OneStep.Ret (F.side m) (F.βs m) X
  · rw [if_neg (not_not_intro hr), if_neg (fun h => h.2 (hR.2 hr))]
  · rw [if_pos hr]
    by_cases hf : f ∈ X
    · rw [if_pos ⟨hf, fun h => hr (hR.1 h)⟩]
    · rw [if_neg (fun h => hf h.1)]
      refine Finset.sum_eq_zero fun fs _ => ?_
      rw [grpCoef_eq_zero _ _ _ _ (fun h => hf (by simpa using h 0)), mul_zero]

theorem swap_sum {ι κ : Type} [Fintype κ] (s : Finset ι) (w : κ → ℝ≥0∞) (a : ℝ≥0∞)
    (g : ι → κ → ℝ≥0∞) :
    ∑ k, w k * (a * ∑ i ∈ s, g i k) = a * ∑ i ∈ s, ∑ k, w k * g i k := by
  calc ∑ k, w k * (a * ∑ i ∈ s, g i k) = ∑ k, ∑ i ∈ s, a * (w k * g i k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ i ∈ s, ∑ k, a * (w k * g i k) := Finset.sum_comm
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]

theorem avg_le {ι : Type} [Fintype ι] {a b B : ℝ≥0∞} (h : a * Fintype.card ι = 1) (T : ι → ℝ≥0∞)
    (hT : ∀ i, T i ≤ B) : a * (b * ∑ i, T i) ≤ b * B :=
  calc a * (b * ∑ i, T i) ≤ a * (b * ∑ _i : ι, B) := by gcongr with i; exact hT i
    _ = (a * Fintype.card ι) * (b * B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ = b * B := by rw [h, one_mul]

theorem fac_mul_card_ennreal :
    ENNReal.ofReal (Lib.OneStep.fac L) * (Fintype.card (Pt (Torus L) × PointSym) : ℝ≥0∞) = 1 := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul Lib.OneStep.fac_nonneg, Lib.OneStep.fac_mul_card, ENNReal.ofReal_one]

theorem difference {ε : ℝ} (K : Construction N ε) (hSide : _root_.YMFlow.Side.Stmt N ε K) :
    Omission.Difference N ε K := by
  intro D hD u hu
  obtain ⟨C1, hC1⟩ := omitted K hSide D hD u hu
  refine ⟨2 ^ D * max C1 0, fun F m hm U e j' hj' => ?_⟩
  have hfun : (fun V => F.S m hm V - F.Sbar m hm V) = Lib.OneStep.Gfun (F.adm m hm) :=
    funext (Lib.OneStep.S_sub_Sbar F m hm)
  have hα : 0 ≤ F.βs m ^ (-u) := Real.rpow_nonneg (by linarith [(F.adm m hm).three_le]) _
  have hB : ∀ V f, eTermSum F m hm (fun X => ¬ F.Retained m X) V f D j' ≤
      ENNReal.ofReal (max C1 0 * F.βs m ^ (-u)) := fun V f =>
    (hC1 F m hm V f j' hj').trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  rw [hfun, tsum_fintype]
  refine (Finset.sum_le_sum fun es _ =>
    mul_le_mul' le_rfl (grpCoef_Gfun_le (F.adm m hm) (by omega) U _)).trans ?_
  rw [swap_sum]
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun q _ => reindex_le (Lib.OneStep.Th (F.side m) q.1)
    (fun v => grpCoef ((F.adm m hm).E q.2) q.2 ((Lib.OneStep.Th (F.side m) q.1).pull U) v) e
    (by linarith))).trans ?_
  rw [Finset.sum_product]
  simp only [← Finset.mul_sum, om_sum_eq]
  refine (avg_le fac_mul_card_ennreal _ fun g => hB _ _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end YMFlow.M2.Proofs.Omission
