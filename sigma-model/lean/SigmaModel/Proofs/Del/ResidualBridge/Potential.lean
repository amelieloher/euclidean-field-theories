module

public import SigmaModel.Proofs.Del.ResidualBridge.Disk
public import SigmaModel.Proofs.Stiff.DiskCovariance.Proof
public import SigmaModel.Proofs.Stiff.GluedCovariance.Potential
public import SigmaModel.Proofs.Stiff.GluedCovariance.SiteTerm
public import SigmaModel.Proofs.Stiff.GluedCovariance.Reindex
public import SigmaModel.Proofs.Stiff.RegularMapDecay.Families
public import SigmaModel.Proofs.Stiff.DiskExtension.Majorant
public import SigmaModel.Proofs.Compact.Minimum.Geometry

/-!
# DelResidualBridge: the covariance bound in disk coordinates (P2:L2784–2798, L3842–3845)

`DiskCovariance` applied with no fixed site to the extension of the endpoint in the frames at
the centres. The kernel in the fine distance is bounded by one in the distance of blocks, with a
rate which depends only on the constants of the extension.
-/

public section

namespace SigmaModel.DelResidualBridge

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.DiskRepresentation
open SigmaModel.GluedCovariance
open MeasureTheory Set Finset

variable {g : Grid} {d : ℕ}

/-- Disk laws only read the potential on the disks. -/
theorem diskLaw_congr {ι : Type} [Fintype ι] {σ b : ℝ} {W W' : EuclidCoords ι d → ℝ}
    (h : ∀ z ∈ diskDomain σ, W z = W' z) : diskLaw σ b W = diskLaw σ b W' := by
  have hm : MeasurableSet (diskDomain σ : Set (EuclidCoords ι d)) :=
    (GluedCovariance.isOpen_diskDomain σ).measurableSet
  have hZ : diskPartition σ b W = diskPartition σ b W' :=
    setIntegral_congr_fun hm fun z hz => by rw [h z hz]
  unfold diskLaw
  rw [hZ]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  rw [h z hz]

/-- The rate of the covariance kernel in the distance of blocks. -/
@[expose] noncomputable def covRate (cs Cs : ℝ) : ℝ := min cs (Real.sqrt (cs / (2 * (Cs + 1))))

theorem covRate_pos {cs Cs : ℝ} (hcs : 0 < cs) (hCs : 0 < Cs) : 0 < covRate cs Cs :=
  lt_min hcs (Real.sqrt_pos.mpr (by positivity))

/-- The covariance kernel of `DiskCovariance`, bounded by a kernel in the block distance. -/
private theorem kernel_le (g : Grid) (hg : g.Legal) {cs Cs : ℝ} (hcs : 0 < cs) (hCs : 0 < Cs)
    (x y : g.X) :
    2 / (cs / (g.L : ℝ)^2) *
        Real.exp (-euclidRate (cs / (g.L : ℝ)^2) (cs / g.L) Cs * siteDist x y) ≤
      2 * (g.L : ℝ)^2 / cs * Real.exp (8 * covRate cs Cs) *
        Real.exp (-covRate cs Cs * siteDist (g.index x) (g.index y)) := by
  have hL : (0 : ℝ) < g.L := by
    have := hg.2.1
    exact_mod_cast (by omega : 0 < g.L)
  have hr := covRate_pos hcs hCs
  have hrate : euclidRate (cs / (g.L : ℝ)^2) (cs / g.L) Cs = covRate cs Cs / g.L := by
    have h3 : cs / (g.L : ℝ)^2 / (2 * (Cs + 1)) = cs / (2 * (Cs + 1)) / (g.L : ℝ)^2 :=
      div_right_comm _ _ _
    rw [euclidRate, h3, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hL.le,
      min_div_div_right hL.le, covRate]
  rw [hrate, mul_assoc, ← Real.exp_add, div_div_eq_mul_div]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h := CentreDiskExtension.siteDist_self_eq x
  have h1 := RegularMapDecay.coarse_dist_le g hg x y
  have h2 := mul_le_mul_of_nonneg_left h1 hr.le
  have h3 : covRate cs Cs / g.L * (siteDist x y : ℝ) =
      covRate cs Cs * ((siteDist x y : ℝ) / g.L) := by ring
  rw [neg_mul, neg_mul, h3]
  linarith

/-- **The covariance bound of the disk law at one coarse field.** -/
theorem disk_covariance {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)} (H : Setting D V e) (hg : g.Legal)
    (hρ : diskRadius D.tests.σ < 1/4) (hσ : D.tests.σ < 1/10) {cs Cs : ℝ} (hcs : 0 < cs)
    (hCs : 0 < Cs)
    (hpot : EuclidPotential (centreExtension D V (fun x => e x)) (cs / (g.L : ℝ)^2))
    (hrange : ConditionalRange cs Cs (centreExtension D V (fun x => e x)))
    (hagree : ∀ z ∈ diskDomain D.tests.σ, centreExtension D V (fun x => e x) z =
      diskBase D V (fun x => e x) (Function.Embedding.refl g.X) z)
    (f h : EuclidCoords g.X d → ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (diskDomain D.tests.σ))
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h (diskDomain D.tests.σ))
    (hbd : ∃ C : ℝ, ∀ z ∈ diskDomain D.tests.σ, |f z|+|h z| ≤ C ∧
      ∀ x, ‖euclidSite (euclidGrad f z) x‖+‖euclidSite (euclidGrad h z) x‖ ≤ C) :
    let μ := diskLaw D.tests.σ D.b (diskPot D V e)
    D.b * |euclidCov μ f h| ≤
      ∑ x, ∑ y, (2 * (g.L : ℝ)^2 / cs * Real.exp (8 * covRate cs Cs) *
        Real.exp (-covRate cs Cs * siteDist (g.index x) (g.index y))) *
        euclidLp μ 2 (fun z => euclidSite (euclidGrad f z) x) *
        euclidLp μ 2 (fun z => euclidSite (euclidGrad h z) y) := by
  intro μ
  let : PseudoMetricSpace g.X := CompactMinimumTools.siteMetric g.fine
  have hL : (0 : ℝ) < g.L := by
    have := hg.2.1
    exact_mod_cast (by omega : 0 < g.L)
  have hγ : 0 < cs / (g.L : ℝ)^2 := div_pos hcs (pow_pos hL 2)
  have haL : 0 < cs / (g.L : ℝ) := div_pos hcs hL
  obtain ⟨Hb, hHsym, hHb, hHm⟩ := hrange
  have hblock := BlockPotential.of_euclid hpot hHsym hHb
  set S := (Finset.univ : Finset g.X) with hSdef
  set e₀ : S ≃ g.X := Equiv.subtypeUnivEquiv Finset.mem_univ with he₀
  set F : EuclidCoords S d → ℝ :=
    fun w => centreExtension D V (fun x => e x) (reindexL e₀.symm w) with hF
  have hFp : BlockPotential F (cs / (g.L : ℝ)^2) (fun x y => Hb (e₀ x) (e₀ y)) :=
    hblock.relabel e₀
  have hFm : ∀ x : S, ∑ y : S, dist x y ^ 2 * Real.exp (cs / g.L * dist x y) *
      Hb (e₀ x) (e₀ y) ≤ Cs := by
    intro x
    refine le_of_eq_of_le (Fintype.sum_equiv e₀ _
      (fun y => Hb (e₀ x) y * (siteDist (e₀ x) y : ℝ)^2 *
        Real.exp (cs * siteDist (e₀ x) y / g.L)) fun y => ?_) (hHm (e₀ x))
    change (siteDist x.val y.val : ℝ)^2 * Real.exp (cs / g.L * (siteDist x.val y.val : ℝ)) *
      Hb x.val y.val = Hb x.val y.val * (siteDist x.val y.val : ℝ)^2 *
      Real.exp (cs * siteDist x.val y.val / g.L)
    rw [div_mul_eq_mul_div]
    ring
  have hwall : ∀ N : ℕ, EuclidPotential (fun z : EuclidCoords S d => F z +
        ∑ x, (penExtension D.tests D.penCut (radialChord D.radial (euclidSite z x) 0) +
          wallApprox D.tests D.wallCut N (radialChord D.radial (euclidSite z x) 0) / D.b))
        (cs / (g.L : ℝ)^2) ∧
      ∃ B : S → S → ℝ, EuclidRange (fun z : EuclidCoords S d => F z +
        ∑ x, (penExtension D.tests D.penCut (radialChord D.radial (euclidSite z x) 0) +
          wallApprox D.tests D.wallCut N (radialChord D.radial (euclidSite z x) 0) / D.b)) B
        (cs / g.L) Cs := by
    intro N
    obtain ⟨hφt, hφc, κ, hκ, hφb⟩ := smoothedSite (d := d) H.valid H.b_pos D.radial D.penCut
      D.wallCut N
    have hs := blockPotential_siteSum (ι := S) hφt hφc hκ hφb
    have hW := hFp.add hs
    rw [add_zero] at hW
    refine ⟨hW.euclidPotential hγ, _, hW.euclidRange haL hCs.le fun x => ?_⟩
    refine le_of_eq_of_le (sum_congr rfl fun y _ => ?_) (hFm x)
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy]
  set G : EuclidCoords g.X d → ℝ := centreExtension D V (fun x => e x) with hG
  have hput : ∀ z : EuclidCoords S d, G (fun c : EuclidCoord g.X d =>
      if h : c.1 ∈ S then z (⟨c.1, h⟩, c.2) else (0 : EuclidCoords g.X d) c) = F z := by
    intro z
    refine congrArg G (funext fun c => ?_)
    rw [reindexL_apply]
    exact dite_eq_left (Finset.mem_univ _)
  have key := DiskCovariance.proof g.X d D.tests H.valid hρ hσ D.b (cs / (g.L : ℝ)^2)
    (cs / g.L) Cs H.b_pos hγ haL hCs.le D.radial D.penCut D.wallCut G S 0
    (fun x hx => absurd (Finset.mem_univ x) hx)
  simp only [hput] at key
  obtain ⟨_, _, hprob, hcov⟩ := key hwall
  set W : EuclidCoords g.X d → ℝ :=
    fun z => G z + ∑ x, diskSite D.tests D.b (euclidSite z x) with hW
  have htr := transfer (ι := g.X) (κ := S) e₀ W
    (fun z => F z + ∑ x : S, diskSite D.tests D.b (euclidSite z x))
    (fun z _ => by
      have h1 : reindexL e₀.symm (reindexL e₀ z) = z := by
        funext q
        rw [reindexL_apply, reindexL_apply, e₀.apply_symm_apply]
      simp only [hW, hF, h1]
      exact congrArg (G z + ·) (Fintype.sum_equiv e₀ _ _ fun x => rfl).symm)
    _ hprob hcov
  have hμ : diskLaw D.tests.σ D.b W = μ := diskLaw_congr fun z hz => by
    simp only [hW, diskPot]
    rw [hagree z hz]
  have h := htr.2 f h hf hh hbd
  rw [hμ] at h
  refine h.trans (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg
  exact kernel_le g hg hcs hCs x y

end SigmaModel.DelResidualBridge
