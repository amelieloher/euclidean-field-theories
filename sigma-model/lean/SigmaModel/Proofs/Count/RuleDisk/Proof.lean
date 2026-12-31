module

public import SigmaModel.Proofs.Count.RuleDisk.ListLine
public import SigmaModel.Proofs.Count.Distance.Distance
public import SigmaModel.Proofs.Step.BulkTests.AngleJet

/-! # CountRuleDisk (L6953–L6957, L6976, L7030–L7040)
The convex segment and a slightly larger disk obey the linear density conditions and budgets.
-/

public section

open scoped ENNReal

namespace SigmaModel
namespace CountRuleDiskAux

open CountRemainder

variable {n : ℕ} {G : Type} [AddCommGroup G]

omit [AddCommGroup G] in
private theorem bulk_line {a d : CountRemainder n G} {sym : Finset (Bool × Bool × Bool)}
    {r M : ℕ} {u p B C : ℝ} {z : ℂ} (hu : 0 < u) (hr : 2 ≤ r)
    (ha : a.bulk.IsRegular sym r M u p B C) (hd : d.bulk.IsRegular sym r M u p B C)
    {B' C' : ℝ}
    (hs : (a.line (d - a) z).bulkSmooth.IsRegular Periods.plane r M u p B')
    (hc : (a.line (d - a) z).bulkCover.IsRegular Periods.plane M u p C') :
    (a.line (d - a) z).bulk.IsRegular sym r M u p B' C' := by
  refine ⟨hs, hc, ?_, ?_, ?_⟩
  · intro x o P E q
    have h₁ := ha.translate x o P E q
    have h₂ := hd.translate x o P E q
    simp only [CountRemainder.bulk] at h₁ h₂
    simp only [CountRemainder.bulk, CountRemainder.line, HSub.hSub, Sub.sub,
      Pi.add_apply, Pi.smul_apply, h₁.1, h₁.2, h₂.1, h₂.2, and_self]
  · intro g hg o P E q
    have h₁ := ha.square g hg o P E q
    have h₂ := hd.square g hg o P E q
    simp only [CountRemainder.bulk] at h₁ h₂
    simp only [CountRemainder.bulk, CountRemainder.line, HSub.hSub, Sub.sub,
      Pi.add_apply, Pi.smul_apply, h₁.1, h₁.2, h₂.1, h₂.2, and_self]
  · intro o P E e v hframe
    obtain ⟨ha0, ha2⟩ := ha.affine o P E e v hframe
    obtain ⟨hd0, hd2⟩ := hd.affine o P E e v hframe
    let f (t : ℝ) := a.bulkSmooth o P E (fun x => tilt hframe (t * (x 0 - o 0 : ℤ)))
    let g (t : ℝ) := d.bulkSmooth o P E (fun x => tilt hframe (t * (x 0 - o 0 : ℤ)))
    have hq : ∀ b ∈ E, ‖Periods.plane.diff (fun _ => tilt hframe 0) b‖ < 4 * u := by
      intro b hb
      simpa [Periods.diff] using (show 0 < 4 * u by positivity)
    have hf : ContDiffAt ℝ 2 f 0 :=
      (RawBulkTests.angleLine_contDiffAt hframe (fun x : Lattice => (x 0 - o 0 : ℤ))
        (fun A => ha.smooth.smooth o P E _ hq 1 A)).of_le (by exact_mod_cast hr)
    have hg : ContDiffAt ℝ 2 g 0 :=
      (RawBulkTests.angleLine_contDiffAt hframe (fun x : Lattice => (x 0 - o 0 : ℤ))
        (fun A => hd.smooth.smooth o P E _ hq 1 A)).of_le (by exact_mod_cast hr)
    constructor
    · change a.bulkSmooth o P E _ + z * (d.bulkSmooth o P E _ - a.bulkSmooth o P E _) = 0
      change a.bulkSmooth o P E _ = 0 at ha0
      change d.bulkSmooth o P E _ = 0 at hd0
      rw [ha0, hd0]
      simp
    · change iteratedDeriv 2 (f + z • (g - f)) 0 = 0
      change iteratedDeriv 2 f 0 = 0 at ha2
      change iteratedDeriv 2 g 0 = 0 at hd2
      have hsub : ContDiffAt ℝ 2 (g - f) 0 := hg.sub hf
      have hsmul : ContDiffAt ℝ 2 (z • (g - f)) 0 := hsub.const_smul z
      rw [iteratedDeriv_add hf hsmul, iteratedDeriv_const_smul hsub,
        iteratedDeriv_sub hg hf, ha2, hd2]
      simp

private theorem agrees_line {T : Periods G} {w : ℝ} {a d : CountRemainder n G}
    (ha : a.bulk.Agrees T w a.smooth a.cover)
    (hd : d.bulk.Agrees T w d.smooth d.cover) (z : ℂ) :
    (a.line (d - a) z).bulk.Agrees T w (a.line (d - a) z).smooth
      (a.line (d - a) z).cover := by
  classical
  have hs : (a.line (d - a) z).smooth = a.smooth + z • (d.smooth - a.smooth) := by
    funext o P E q
    change a.foldedSmooth o P E q + z * (d.foldedSmooth o P E q - a.foldedSmooth o P E q) +
      (a.periodSmooth o P E q + z * (d.periodSmooth o P E q - a.periodSmooth o P E q)) =
      (a.foldedSmooth o P E q + a.periodSmooth o P E q) +
      z * ((d.foldedSmooth o P E q + d.periodSmooth o P E q) -
        (a.foldedSmooth o P E q + a.periodSmooth o P E q))
    ring
  have hc : (a.line (d - a) z).cover = a.cover + z • (d.cover - a.cover) := by
    funext P E q
    change a.foldedCover P E q + z * (d.foldedCover P E q - a.foldedCover P E q) +
      (a.periodCover P E q + z * (d.periodCover P E q - a.periodCover P E q)) =
      (a.foldedCover P E q + a.periodCover P E q) +
      z * ((d.foldedCover P E q + d.periodCover P E q) -
        (a.foldedCover P E q + a.periodCover P E q))
    ring
  rw [hs, hc]
  intro P E hP hE q
  obtain ⟨ha1, ha2⟩ := ha P E hP hE q
  obtain ⟨hd1, hd2⟩ := hd P E hP hE q
  constructor
  · intro o ho
    change a.smooth (T.proj o) (P.image T.proj) (E.image T.projEdge) q +
      z * (d.smooth (T.proj o) (P.image T.proj) (E.image T.projEdge) q -
        a.smooth (T.proj o) (P.image T.proj) (E.image T.projEdge) q) =
      a.bulk.smooth o P E (fun x => q (T.proj x)) +
        z * (d.bulk.smooth o P E (fun x => q (T.proj x)) -
          a.bulk.smooth o P E (fun x => q (T.proj x)))
    rw [ha1 o ho, hd1 o ho]
  · change a.cover (P.image T.proj) (E.image T.projEdge) q +
      z * (d.cover (P.image T.proj) (E.image T.projEdge) q -
        a.cover (P.image T.proj) (E.image T.projEdge) q) =
      a.bulk.cover P E (fun x => q (T.proj x)) +
        z * (d.bulk.cover P E (fun x => q (T.proj x)) -
          a.bulk.cover P E (fun x => q (T.proj x)))
    rw [ha2, hd2]

private theorem scales_pos (hn : 3 ≤ n) {L : ℕ} (hL : 2 ≤ L)
    {H P D : ℝ} (hH : 1 < H) (N k : ℕ) :
    let s : StepScales n := ⟨L, H, P, D, N⟩
    0 < s.δ k ∧ 0 < s.ω k ∧ 0 < s.u k := by
  intro s
  have hγ : 0 ≤ stiffGamma n L := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
    unfold stiffGamma
    exact div_nonneg (mul_nonneg (by linarith) hl) (by positivity)
  have hh : 1 < stepH n L H (N - k) := by
    unfold stepH
    linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) (N - k))]
  refine ⟨?_, Real.exp_pos _, stepU_pos (n := n) (L := L) (by omega) (by omega) hH P (N - k)⟩
  exact div_pos (Real.rpow_pos_of_pos (Real.log_pos hh) _) (by positivity)

private theorem radius_margin {v : ℝ≥0∞} {R : ℝ}
    (hR : 0 < R) (hprod : ENNReal.ofReal R * v ≤ 1) :
    ∃ R' > R, R' * v.toReal ≤ 2 := by
  have hp := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hprod
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.le, ENNReal.toReal_one] at hp
  let R' := R + (v.toReal + 1)⁻¹
  have hpos : 0 < v.toReal + 1 := by positivity
  refine ⟨R', lt_add_of_pos_right R (inv_pos.mpr hpos), ?_⟩
  dsimp [R']
  rw [add_mul, ← div_eq_inv_mul]
  have hfrac : v.toReal / (v.toReal + 1) ≤ 1 :=
    (div_le_one hpos).2 (by linarith)
  linarith

private theorem norm_components (T : Periods G) (s : StepScales n) (i : ℕ)
    (hδ : 0 < s.δ i) (hω : 0 < s.ω i) (a : CountRemainder n G)
    (hfin : a.atLevel T s i 7 32 < ∞) :
    let D := (a.atLevel T s i 7 32).toReal
    smoothNorm Periods.plane 7 (s.M i) (s.u i) 32 a.bulkSmooth ≤
        ENNReal.ofReal (D * s.δ i) ∧
    smoothNorm T 7 (s.M i) (s.u i) 32 a.foldedSmooth ≤ ENNReal.ofReal (D * s.δ i) ∧
    smoothNorm T 7 (s.M i) (s.u i) 32 a.periodSmooth ≤ ENNReal.ofReal (D * s.δ i) ∧
    coverNorm Periods.plane (s.M i) 32 a.bulkCover ≤ ENNReal.ofReal (D * s.ω i) ∧
    coverNorm T (s.M i) 32 a.foldedCover ≤ ENNReal.ofReal (D * s.ω i) ∧
    coverNorm T (s.M i) 32 a.periodCover ≤ ENNReal.ofReal (D * s.ω i) := by
  intro D
  have h : a.norm T 7 (s.M i) (s.u i) 32 (s.δ i) (s.ω i) ≤ ENNReal.ofReal D :=
    (ENNReal.ofReal_toReal hfin.ne).ge
  unfold CountRemainder.norm at h
  simp only [max_le_iff, ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hδ))
    ENNReal.ofReal_ne_top, ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hω))
    ENNReal.ofReal_ne_top] at h
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2.1, h.2.2.2⟩

private theorem disk_line_regular [Nonempty (Sph n)] {T : Periods G} {s : StepScales n} {i : ℕ}
    {w : ℝ} {a d : CountRemainder n G} (hδ : 0 < s.δ i) (hω : 0 < s.ω i) (hu : 0 < s.u i)
    (ha : a.Admitted T turnCodes s i 8 64 2 w) (hd : d.Admitted T turnCodes s i 8 64 2 w)
    (hfin : (d - a).atLevel T s i 7 32 < ∞) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : ℂ)
    (hz : ‖z - (t : ℂ)‖ * ((d - a).atLevel T s i 7 32).toReal ≤ 2) :
    (a.line (d - a) z).Admitted T turnCodes s i 7 32 4 w := by
  let D := ((d - a).atLevel T s i 7 32).toReal
  obtain ⟨hb, hf, hp, hbc, hfc, hpc⟩ := norm_components T s i hδ hω (d - a) hfin
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hsδ : 2 * s.δ i + ‖z - (t : ℂ)‖ * (D * s.δ i) ≤ 4 * s.δ i := by
    nlinarith [mul_le_mul_of_nonneg_right hz hδ.le]
  have hsω : 2 * s.ω i + ‖z - (t : ℂ)‖ * (D * s.ω i) ≤ 4 * s.ω i := by
    nlinarith [mul_le_mul_of_nonneg_right hz hω.le]
  have lower {J : Type} [AddCommGroup J] {U : Periods J} {F : TermFamily ℂ n J}
      (h : F.IsRegular U 8 (s.M i) (s.u i) 64 (2 * s.δ i)) :
      F.IsRegular U 7 (s.M i) (s.u i) 32 (2 * s.δ i) :=
    smooth_regular_lower h hu (by decide) (by norm_num)
  have lowerC {J : Type} [AddCommGroup J] {U : Periods J} {F : WeightFamily ℂ n J}
      (h : F.IsRegular U (s.M i) (s.u i) 64 (2 * s.ω i)) :
      F.IsRegular U (s.M i) (s.u i) 32 (2 * s.ω i) := h.mono_exp (by norm_num)
  have Hs {J : Type} [AddCommGroup J] {U : Periods J} {F H : TermFamily ℂ n J}
      (hF : F.IsRegular U 8 (s.M i) (s.u i) 64 (2 * s.δ i))
      (hH : H.IsRegular U 8 (s.M i) (s.u i) 64 (2 * s.δ i))
      (hh : smoothNorm U 7 (s.M i) (s.u i) 32 (H - F) ≤ ENNReal.ofReal (D * s.δ i)) :
      (F + z • (H - F)).IsRegular U 7 (s.M i) (s.u i) 32 (4 * s.δ i) :=
    (term_line (lower hF) (lower hH) hu (mul_nonneg hD hδ.le) hh ht z).mono hsδ
  have Hc {J : Type} [AddCommGroup J] {U : Periods J} {F H : WeightFamily ℂ n J}
      (hF : F.IsRegular U (s.M i) (s.u i) 64 (2 * s.ω i))
      (hH : H.IsRegular U (s.M i) (s.u i) 64 (2 * s.ω i))
      (hh : coverNorm U (s.M i) 32 (H - F) ≤ ENNReal.ofReal (D * s.ω i)) :
      (F + z • (H - F)).IsRegular U (s.M i) (s.u i) 32 (4 * s.ω i) :=
    (cover_line (lowerC hF) (lowerC hH) (mul_nonneg hD hω.le) hh ht z).mono hsω
  obtain ⟨haB, haF, haP, haFC, haPC, haA⟩ := ha
  obtain ⟨hdB, hdF, hdP, hdFC, hdPC, hdA⟩ := hd
  have hbA : a.bulk.IsRegular turnCodes 7 (s.M i) (s.u i) 32 (2 * s.δ i) (2 * s.ω i) :=
    ⟨lower haB.smooth, lowerC haB.cover, haB.translate, haB.square, haB.affine⟩
  have hbD : d.bulk.IsRegular turnCodes 7 (s.M i) (s.u i) 32 (2 * s.δ i) (2 * s.ω i) :=
    ⟨lower hdB.smooth, lowerC hdB.cover, hdB.translate, hdB.square, hdB.affine⟩
  exact ⟨bulk_line hu (by decide) hbA hbD (Hs haB.smooth hdB.smooth hb)
    (Hc haB.cover hdB.cover hbc), Hs haF hdF hf, Hs haP hdP hp,
    Hc haFC hdFC hfc, Hc haPC hdPC hpc, agrees_line haA hdA z⟩

end CountRuleDiskAux

theorem CountRuleDisk.proof : CountRuleDisk.Stmt := by
  intro n hn φ hφ Cl hCl
  refine ⟨2, 1, one_pos, ?_⟩
  intro L hL hL2 hEven T V hT hV σ rate C ρ ha hC hρ hρ' hcoef hdiff
  refine ⟨1, le_rfl, fun W hW => ⟨1, le_rfl, fun K hK => ⟨3, 1001, le_rfl, by norm_num,
    fun C₀ hC₀ P Dlog hP hD => ⟨2, by norm_num, fun H hH e v hframe => ?_⟩⟩⟩⟩
  intro j hj G G' _ _ _ _ U U' w w' hcoarse hlong hlong' hw hm hm' i hi s
  have hH' : 1 < H := by linarith
  have hpos k : 0 < s.δ k ∧ 0 < s.ω k ∧ 0 < s.u k :=
    CountRuleDiskAux.scales_pos hn hL2 hH' (i + j) k
  refine ⟨fun k _ => ⟨(hpos k).1, (hpos k).2.1⟩, ?_⟩
  intro a d ha hd dist
  have hfin : dist < ∞ :=
    (CountRunDistance.proof U s i (hpos i).1 (hpos i).2.1 w d a hd ha).trans_lt (by norm_num)
  refine ⟨hfin, fun t ht R hR hprod => ?_⟩
  obtain ⟨R', hR', hR'prod⟩ := CountRuleDiskAux.radius_margin hR hprod
  refine ⟨R', hR', fun z hz => ?_⟩
  have : Nonempty (Sph n) := ⟨tilt hframe 0⟩
  have hdist : ‖z - (t : ℂ)‖ ≤ R' := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    exact hz.le
  exact CountRuleDiskAux.disk_line_regular (hpos i).1 (hpos i).2.1 (hpos i).2.2 ha hd hfin ht z
    ((mul_le_mul_of_nonneg_right hdist ENNReal.toReal_nonneg).trans hR'prod)

end SigmaModel

