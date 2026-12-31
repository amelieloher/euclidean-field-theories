module

public import SigmaModel.Proofs.Compact.Minimum.RootRegularity
public import SigmaModel.Proofs.Compact.Minimum.LinearCompose
public import SigmaModel.Proofs.Compact.Minimum.AnchorComposition

/-!
# Derivatives of the minimum-spin readout after implicit differentiation
(P2:L1053).
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

variable {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {b τ r E : ℝ} {I : Incoming g n}

@[expose] def FamilyData.readout (F : FamilyData g φ b τ I r E) (x : g.X)
    (p : CoarseArray g n) : Amb n := graphRead g φ I.K (F.root p, p) x

theorem family_graph_smooth (F : FamilyData g φ b τ I r E) (P : ParameterSetup g φ τ r I)
    (x : g.X) (p : CoarseArray g n) (hp : p ∈ parameterDomain g τ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun u : JointArray g n => graphRead g φ I.K u x) (F.root p, p) := by
  have hz := (family_root_property F P p hp).1
  have hz' : F.root p ∈ Metric.closedBall 0 (2 * r) :=
    Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans (by linarith [P.r_pos]))
  obtain ⟨J, _, _⟩ := family_jointPoint F P _ p hp hz'
  have hP (Y : g.Y) : ambientArray p Y ≠ 0 := by
    intro he
    have h := (J.input_norm Y).1
    norm_num [he] at h
  have hpred : predicted g φ I.K p x ≠ 0 := by
    intro he
    have h := J.predict_norm x
    norm_num [he] at h
  have ht : ‖tangentPart g φ I.K (F.root p, p) x‖ < 1 := by
    rw [tangentPart_eq g φ I.K (F.root p, p) J.T J.pole_eq]
    exact (J.coordinate_bound x).trans_lt (by linarith [P.τ_small])
  exact graphRead_smooth g φ I.K _ hP x hpred ht

theorem readout_smooth (F : FamilyData g φ b τ I r E) (P : ParameterSetup g φ τ r I)
    (hs : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F.root (parameterDomain g τ))
    (x : g.X) (p : CoarseArray g n) (hp : p ∈ parameterDomain g τ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F.readout x) p := by
  have hs' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => (F.root p, p)) p :=
    ((hs p hp).contDiffAt ((parameterDomain_open g τ).mem_nhds hp)).prodMk contDiffAt_id
  exact ContDiffAt.comp (g := fun u : JointArray g n => graphRead g φ I.K u x)
    p (family_graph_smooth F P x p hp) hs'

theorem join_root_eval {Z : Type*} {X Y : Type} [Fintype X] [Fintype Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : Z → X → ℝ) (g : Z → Y → ℝ) (p : Z) (k : ℕ) (d : Fin k → Z)
    (hf : ContDiffAt ℝ k f p) (hg : ContDiffAt ℝ k g p) (j : X ⊕ Y) :
    iteratedFDeriv ℝ k (fun p => joinArray (f p, g p)) p d j =
      Sum.elim (iteratedFDeriv ℝ k f p d) (iteratedFDeriv ℝ k g p d) j := by
  have hs := hf.prodMk hg
  have h := (joinArray (X := X) (Y := Y)).iteratedFDeriv_comp_left hs le_rfl
  have h' := congrArg (fun M => M d j) h
  change iteratedFDeriv ℝ k (fun p => joinArray (f p, g p)) p d j =
    joinArray (iteratedFDeriv ℝ k (fun p => (f p, g p)) p d) j at h'
  rw [h']
  rcases j with i | j
  · change (iteratedFDeriv ℝ k (fun p => (f p, g p)) p d).1 i = _
    have he := (ContinuousLinearMap.fst ℝ (X → ℝ) (Y → ℝ)).iteratedFDeriv_comp_left
      hs le_rfl
    exact congrArg (fun M => M d i) he.symm
  · change (iteratedFDeriv ℝ k (fun p => (f p, g p)) p d).2 j = _
    have he := (ContinuousLinearMap.snd ℝ (X → ℝ) (Y → ℝ)).iteratedFDeriv_comp_left
      hs le_rfl
    exact congrArg (fun M => M d j) he.symm

theorem join_root_decay (F : FamilyData g φ b τ I r E) (p : CoarseArray g n)
    {B a : ℝ} (hB : 1 ≤ B)
    (hs : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F.root p)
    (hroot : ∀ k : ℕ, 0 < k → k ≤ 3 → ∀ J : Fin k → g.Y × Fin n, ∀ j i,
      |iteratedFDeriv ℝ k F.root p (fun s => Pi.single (J s) 1) i| ≤
        B * Real.exp (-a * siteDist (g.index i.1) (J j).1))
    (k : ℕ) (hk : 0 < k) (hk3 : k ≤ 3) (J : Fin k → g.Y × Fin n)
    (j : Fin k) (i : JointLabels g n) :
    ‖iteratedFDeriv ℝ k (fun p => joinArray (F.root p, p)) p
      (fun s => Pi.single (J s) 1) i‖ ≤
      B * Real.exp (-a * siteDist (jointLabel g i) (J j).1) := by
  rw [join_root_eval F.root (fun p : CoarseArray g n => p) p k
    (fun s => Pi.single (J s) 1) (hs.of_le (by simp)) contDiffAt_id i]
  rcases i with i | i
  · exact hroot k hk hk3 J j i
  · change ‖iteratedFDeriv ℝ k id p (fun s => Pi.single (J s) 1) i‖ ≤ _
    have he := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : g.Y × Fin n => ℝ) i).iteratedFDeriv_comp_left
      (f := (id : CoarseArray g n → CoarseArray g n)) (x := p)
      (contDiffAt_id (n := k)) le_rfl
    have h' := congrArg (fun M => M (fun s => Pi.single (J s) 1)) he
    change iteratedFDeriv ℝ k
      (fun z : CoarseArray g n => z i) p (fun s => Pi.single (J s) 1) =
      iteratedFDeriv ℝ k id p (fun s => Pi.single (J s) 1) i at h'
    rw [← h']
    apply (linear_deriv_bound (ContinuousLinearMap.proj i) p (fun j : g.Y × Fin n => Pi.single j 1)
      (fun j => Real.exp (-a * siteDist i.1 j.1)) (fun _ => Real.exp_nonneg _) _ k hk J j).trans
    · exact le_mul_of_one_le_left (Real.exp_nonneg _) hB
    · intro l
      by_cases he : l = i
      · subst l
        simp [siteDist]
      · simp [Ne.symm he, Real.exp_nonneg]

/-- A derivative of the spin readout in scalar parameter directions has
diameter decay including its output block. -/
theorem scalar_readout_bound (F : FamilyData g φ b τ I r E) (P : ParameterSetup g φ τ r I)
    {L : ℕ} (_hn : 1 ≤ n) (hblock : ∀ Y, (g.block Y).card ≤ (L + 1) ^ 2)
    (p : CoarseArray g n) (hp : p ∈ parameterDomain g τ)
    {B C a : ℝ} (ha : 0 < a) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hs : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F.root p)
    (hroot : ∀ k : ℕ, 0 < k → k ≤ 3 → ∀ J : Fin k → g.Y × Fin n, ∀ j i,
      |iteratedFDeriv ℝ k F.root p (fun s => Pi.single (J s) 1) i| ≤
        B * Real.exp (-a * siteDist (g.index i.1) (J j).1))
    (hgraph : ∀ k : ℕ, 0 < k → k ≤ 3 → ∀ J : Fin k → JointLabels g n, ∀ j x,
      ‖iteratedFDeriv ℝ k (fun u => graphRead g φ I.K u x) (F.root p, p)
        (implicitDirection ∘ J)‖ ≤ C *
        Real.exp (-a * siteDist (g.index x) (jointLabel g (J j))))
    (k : ℕ) (hk : 0 < k) (hk3 : k ≤ 3) (J : Fin k → g.Y × Fin n) (x : g.X) :
    ‖iteratedFDeriv ℝ k (F.readout x) p (fun s => Pi.single (J s) 1)‖ ≤
      partitionBudget * C * B ^ 3 * (massBound n L (a / 12)) ^ 3 *
        Real.exp (-(a / 24) * diameter (Fin.cons (g.index x) (fun j => (J j).1))) := by
  let _ := siteMetric g.coarse
  let N := massBound n L (a / 12)
  have hN : 1 ≤ N := massBound_ge_one n L (by positivity)
  have hN0 : 0 ≤ N := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hbudget0 : 0 ≤ partitionBudget := by linarith [partitionBudget_ge_one]
  let read : JointLabels g n → ℝ := joinArray (F.root p, p)
  let f : (JointLabels g n → ℝ) → Amb n := fun w => graphRead g φ I.K (splitArray w) x
  let q : CoarseArray g n → JointLabels g n → ℝ := fun w => joinArray (F.root w, w)
  have hq : ContDiffAt ℝ k q p :=
    ((joinArray (X := g.X × Fin n) (Y := g.Y × Fin n)).contDiff.contDiffAt.comp p
      ((hs.of_le (by simp : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).prodMk contDiffAt_id))
  have hgs : ContDiffAt ℝ k (fun u => graphRead g φ I.K u x) (F.root p, p) :=
    (family_graph_smooth F P x p hp).of_le (by simp)
  have hf : ContDiffAt ℝ k f (q p) := by
    have h := hgs
    rw [← split_join (F.root p, p)] at h
    exact h.comp (q p) (splitArray (X := g.X × Fin n) (Y := g.Y × Fin n)).contDiff.contDiffAt
  have hrate : a / 12 ≤ a / (4 * k) := by
    apply div_le_div_of_nonneg_left ha.le (by positivity)
    have : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
    linarith
  have hsum (Y : g.Y) : ∑ i : JointLabels g n,
      Real.exp (-(a / (4 * k)) * siteDist (jointLabel g i) Y) ≤ N := by
    apply (Finset.sum_le_sum (fun i _ => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hrate) (by positivity)))).trans
    exact joint_massBound g n L hblock (by positivity) _
  have houter (m : ℕ) (hm : 0 < m) (hmk : m ≤ k) (i : Fin m)
      (s : Fin m → JointLabels g n) (v : Fin m → ℝ) :
      ‖iteratedFDeriv ℝ m f (q p) (fun i => Pi.single (s i) (v i))‖ ≤
        C * Real.exp (-a * siteDist (g.index x) (jointLabel g (s i))) * ∏ i, ‖v i‖ := by
    have he (j : Fin m) : (Pi.single (s j) (v j) : JointLabels g n → ℝ) =
        v j • Pi.single (s j) 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    simp_rw [he, ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs,
      Finset.abs_prod]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h := iteratedFDeriv_comp_linear_at splitArray (fun u => graphRead g φ I.K u x)
      (q p) m (by
        rw [show splitArray (q p) = (F.root p, p) from split_join _]
        exact hgs.of_le (by exact_mod_cast hmk)) (fun j => Pi.single (s j) 1)
    change iteratedFDeriv ℝ m f (q p) (fun j => Pi.single (s j) 1) = _ at h
    rw [h, show splitArray (q p) = (F.root p, p) from split_join _]
    simp only [Function.comp_def, split_single]
    exact hgraph m hm (hmk.trans hk3) s i x
  have hbound (j : Fin k) :
      ‖iteratedFDeriv ℝ k (F.readout x) p (fun s => Pi.single (J s) 1)‖ ≤
        partitionBudget * C * B ^ 3 * N ^ 3 *
          Real.exp (-(a / 12) * siteDist (g.index x) (J j).1) := by
    have h := composition_anchor_decay hk (jointLabel g) (fun j => (J j).1)
      (g.index x) p f q (fun s => Pi.single (J s) 1) hf hq ha hB hC hN hsum houter
      (fun m hm hmk K i j => join_root_decay F p hB hs hroot m hm (hmk.trans hk3) (J ∘ K) j i) j
    have he : f ∘ q = F.readout x := by
      funext p
      simp [f, q, FamilyData.readout, split_join]
    rw [he] at h
    apply h.trans
    apply mul_le_mul
    · exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (partitionBudget_le k
        (hk3.trans (by decide))) hC) (pow_le_pow_right₀ hB hk3) (by positivity) (by positivity))
        (pow_le_pow_right₀ hN hk3) (by positivity) (by positivity)
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrate) (by positivity))
    · positivity
    · positivity
  have h := anchored_diameter_bound hk (show 0 ≤ a / 12 by positivity)
    (B := partitionBudget * C * B ^ 3 * N ^ 3) (by positivity) (g.index x)
    (fun j => (J j).1) hbound
  simpa only [show a / 12 / 2 = a / 24 by ring] using h

end

end SigmaModel.CompactMinimumTools

