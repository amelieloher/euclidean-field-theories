module

public import SigmaModel.Proofs.Drift.FoldingJets.Calculus
public import SigmaModel.Proofs.Drift.MapRegularity.DerivativeCauchy
public import SigmaModel.Proofs.Drift.MapRegularity.FiberLimit
public import SigmaModel.Proofs.Drift.MapRegularity.DirectionNormalization
public import SigmaModel.Proofs.Drift.MapRegularity.Localization
public import SigmaModel.Proofs.Drift.MapRegularity.TensorFoldInputs
import SigmaModel.Proofs.Obs.TorusStep.SiteDist

/-!
# Transfer of square time jets to plane entries

Paper L2430–L2439. The square functions converge at every fixed
time and their fourth derivative is uniformly bounded.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace SigmaModel.DriftFoldingJets

open DriftMapRegularity

theorem plane_time_entry {m : ℕ} [NeZero m] (I : Fin m → Lattice)
    {r a J : ℝ} (ha : 0 ≤ a) (hJ : 0 ≤ J)
    (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ)
    (hs : ∀ n u, u ∈ Ioo (-r) r → ContDiffAt ℝ 4 (F n) u)
    (hb : ∀ n j, j ≤ 4 → ∀ u ∈ Ioo (-r) r,
      let P := Periods.square (n+3) (n+3)
      Real.exp (a * ⨆ i, ⨆ l, P.dist (P.proj (I i)) (P.proj (I l))) *
        |iteratedDeriv j (F n) u| ≤ J)
    (hl : ∀ u ∈ Ioo (-r) r, Tendsto (fun n => F n u) atTop (𝓝 (G u))) :
    ContDiffOn ℝ 3 G (Ioo (-r) r) ∧
      ∀ j ≤ 3, ∀ u ∈ Ioo (-r) r,
        Tendsto (fun n => iteratedDeriv j (F n) u) atTop (𝓝 (iteratedDeriv j G u)) ∧
        Real.exp (a * ⨆ i, ⨆ l, euclNorm (I l - I i)) * |iteratedDeriv j G u| ≤ J := by
  have hder (n j : ℕ) (hj : j ≤ 3) (u : ℝ) (hu : u ∈ Ioo (-r) r) :
      HasDerivAt (iteratedDeriv j (F n)) (iteratedDeriv (j+1) (F n) u) u :=
    hasDerivAt_iteratedDeriv_of_contDiffAt
      (show ContDiffAt ℝ (4 : ℕ) (F n) u by exact_mod_cast hs n u hu) (by omega)
  have hbound (n j : ℕ) (hj : j ≤ 3) (u : ℝ) (hu : u ∈ Ioo (-r) r) :
      |iteratedDeriv (j+1) (F n) u| ≤ J := by
    let P := Periods.square (n+3) (n+3)
    obtain ⟨_,_,hmetric⟩ := TorusSiteDist.proof
    have hD : 0 ≤ ⨆ i, ⨆ l, P.dist (P.proj (I i)) (P.proj (I l)) :=
      ((hmetric _ P).nonneg (P.proj (I 0)) (P.proj (I 0))).trans
        ((Finite.le_ciSup (fun l : Fin m => P.dist (P.proj (I 0)) (P.proj (I l))) 0).trans
          (Finite.le_ciSup (fun i : Fin m => ⨆ l : Fin m,
            P.dist (P.proj (I i)) (P.proj (I l))) 0))
    exact (le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg ha hD))).trans (hb n (j+1) (by omega) u hu)
  obtain ⟨hCD,hjet⟩ := jets_of_value_limits isOpen_Ioo (convex_Ioo _ _) F G 3
    (fun _ => J) (fun _ => hJ) hder hbound hl
  refine ⟨by exact_mod_cast hCD, fun j hj u hu => ⟨hjet j hj u hu, ?_⟩⟩
  have hN : Tendsto (fun n : ℕ => n+3) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  have he : ∀ᶠ n in atTop, ∀ i l : Fin m, (Periods.square (n+3) (n+3)).dist
      ((Periods.square (n+3) (n+3)).proj (I i)) ((Periods.square (n+3) (n+3)).proj (I l)) =
      euclNorm (I l-I i) := eventually_all.mpr fun i =>
        eventually_all.mpr fun l => eventually_dist_square _ hN (I i) (I l)
  apply le_of_tendsto ((hjet j hj u hu).abs.const_mul
    (Real.exp (a * ⨆ i, ⨆ l, euclNorm (I l-I i))))
  filter_upwards [he] with n hn
  simpa only [hn] using hb n j (by omega) u hu

theorem fold_time_jets {d n : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    (U : ℝ → DriftTensor d Lattice (n+1)) {r a J : ℝ} (ha : 0 < a) (hJ : 0 ≤ J)
    (I : Fin (n+1) → X) (w : Fin (n+1) → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hs : ∀ K u, u ∈ Ioo (-r) r → ContDiffAt ℝ 3 (fun t => U t K w) u)
    (hb : ∀ j ≤ 3, ∀ u ∈ Ioo (-r) r,
      driftTensorNorm (fun x y => euclNorm (y-x)) a
        (fun K v => iteratedDeriv j (fun t => U t K v) u) ≤ ENNReal.ofReal J) :
    ContDiffOn ℝ 3 (fun t => driftFoldTensor P (U t) I w) (Ioo (-r) r) ∧
      ∀ j ≤ 3, ∀ u ∈ Ioo (-r) r,
        iteratedDeriv j (fun t => driftFoldTensor P (U t) I w) u =
          driftFoldTensor P (fun K v => iteratedDeriv j (fun t => U t K v) u) I w := by
  let Z := ∀ i : Fin n, {z : Lattice // P.proj z = I i.succ}
  let K (z : Z) : Fin (n+1) → Lattice := Fin.cons (P.lift (I 0)) fun i => (z i).val
  let q := a / (n+1)
  have hq : 0 < q := by dsimp [q]; positivity
  let e (z : Z) (i : Fin n) := (z i).val - P.lift (I 0)
  have he : Function.Injective e := by
    intro z z' h
    funext i
    exact Subtype.ext (sub_left_inj.mp (congrFun h i))
  let b (z : Z) := J * ∏ i, Real.exp (-q * euclNorm (e z i))
  have hsum : Summable b :=
    (((summable_slots (summable_exp_lattice hq) (fun _ => Real.exp_nonneg _) n).1
      ).comp_injective he).mul_left J
  have hdom (z : Z) (j : ℕ) (hj : j ≤ 3) (u : ℝ) (hu : u ∈ Ioo (-r) r) :
      ‖iteratedDeriv j (fun t => U t (K z) w) u‖ ≤ b z := by
    let D := ⨆ i, ⨆ l, euclNorm (K z l - K z i)
    have hD (i l : Fin (n+1)) : euclNorm (K z l - K z i) ≤ D :=
      (Finite.le_ciSup (fun l => euclNorm (K z l - K z i)) l).trans
        (Finite.le_ciSup (fun i => ⨆ l, euclNorm (K z l - K z i)) i)
    have hD₀ : 0 ≤ D := (ObsTorus.euclNorm_nonneg _).trans (hD 0 0)
    have hsumD : ∑ i, euclNorm (e z i) ≤ (n : ℝ)*D := by
      calc
        _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum fun i _ => hD 0 i.succ
        _ = _ := by simp
    have hqD : q * ∑ i, euclNorm (e z i) ≤ a * D := by
      dsimp only [q]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left hsumD ha.le
      nlinarith [mul_nonneg ha.le hD₀]
    rw [Real.norm_eq_abs]
    refine (entry_abs_le hJ (hb j hj u hu) (K z) w hw).trans ?_
    dsimp only [b]
    apply mul_le_mul_of_nonneg_left _ hJ
    rw [← Real.exp_sum, ← Finset.mul_sum]
    exact Real.exp_le_exp.mpr (by linarith)
  have h := iteratedDeriv_tsum_on isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun z t => U t (K z) w) 3 b hsum
    (fun z u hu => by exact_mod_cast hs (K z) u hu) hdom
  exact_mod_cast h

theorem finite_fold_jet_error {d n s : ℕ} [NeZero s]
    (U : ℝ → DriftTensor d Lattice (n+1))
    (V : ℝ → DriftTensor d (Site s s) (n+1))
    {r a b J A : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (ha : 0 < a) (hb : 0 < b)
    (hJ : 0 ≤ J) (hA : 0 ≤ A)
    (hUs : ∀ I w u, u ∈ Ioo (-r) r → ContDiffAt ℝ 3 (fun t => U t I w) u)
    (hUb : ∀ j ≤ 3, ∀ u ∈ Ioo (-r) r,
      driftTensorNorm (fun x y => euclNorm (y-x)) a
        (fun I w => iteratedDeriv j (fun t => U t I w) u) ≤ ENNReal.ofReal J)
    (hVs : ∀ I w u, u ∈ Ioo (-r) r → ContDiffAt ℝ 3 (fun t => V t I w) u)
    (hVb : ∀ j ≤ 3, ∀ u ∈ Ioo (-r) r,
      driftTensorNorm (Periods.square s s).dist 0
        (fun I w => iteratedDeriv j (fun t => V t I w) u) ≤ ENNReal.ofReal J)
    (hfold : ∀ u ∈ Ioo (-r) r,
      driftTensorNorm (Periods.square s s).dist 0
        (fun I w => V u I w - driftFoldTensor (Periods.square s s) (U u) I w) ≤
          ENNReal.ofReal (A * Real.exp (-b*s))) :
    let R := (∑' z : Lattice, Real.exp (-(a / (2 * (n+1))) * euclNorm z)) ^ n
    ∀ j ≤ 2, driftTensorNorm (Periods.square s s).dist 0
      (fun I w => iteratedDeriv j (fun t => V t I w) 0 -
        driftFoldTensor (Periods.square s s) (fun K v => iteratedDeriv j (fun t => U t K v) 0)
          I w) ≤ ENNReal.ofReal
            ((8*A/(r/3)^2 + 20*(J+J*R)*(r/3)) * Real.exp (-(b/3)*s)) := by
  intro R j hj
  let P := Periods.square s s
  have hR : 0 ≤ R := pow_nonneg (tsum_nonneg fun _ => Real.exp_nonneg _) _
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  simp only [zero_mul, Real.exp_zero, one_mul]
  let f (t : ℝ) := V t I w - driftFoldTensor P (U t) I w
  obtain ⟨hs, hjet⟩ := fold_time_jets P U ha hJ I w hw (fun K u hu => hUs K w u hu) hUb
  have hfs (u : ℝ) (hu : u ∈ Ioo (-r) r) : ContDiffAt ℝ 3 f u :=
    (hVs I w u hu).sub (hs.contDiffAt (isOpen_Ioo.mem_nhds hu))
  have he (k : ℕ) (hk : k ≤ 3) (u : ℝ) (hu : u ∈ Ioo (-r) r) :
      iteratedDeriv k f u =
        iteratedDeriv k (fun t => V t I w) u -
        driftFoldTensor P (fun K v => iteratedDeriv k (fun t => U t K v) u) I w := by
    unfold f
    rw [iteratedDeriv_fun_sub
      ((hVs I w u hu).of_le (by exact_mod_cast hk))
      ((hs.contDiffAt (isOpen_Ioo.mem_nhds hu)).of_le (by exact_mod_cast hk)), hjet k hk u hu]
  have hfb (u : ℝ) (hu : u ∈ Ioo (-r) r) : |iteratedDeriv 3 f u| ≤ J+J*R := by
    rw [he 3 (by decide) u hu]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · simpa only [zero_mul, Real.exp_zero, one_mul] using
        weighted_entry_le hJ (hVb 3 (by decide) u hu) I w hw
    · have H := (folded_tensor_bound P ha hJ (hUb 3 (by decide) u hu) I w hw).2
      have hD : 0 ≤ ⨆ i, ⨆ l, P.dist (I i) (I l) := by
        obtain ⟨_, _, hm⟩ := TorusSiteDist.proof
        exact ((hm _ P).nonneg (I 0) (I 0)).trans
          ((Finite.le_ciSup (fun l => P.dist (I 0) (I l)) 0).trans
            (Finite.le_ciSup (fun i => ⨆ l, P.dist (I i) (I l)) 0))
      exact H.trans (mul_le_of_le_one_right (mul_nonneg hJ hR)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hD)))
  have hfv (u : ℝ) (hu : u ∈ Ioo (-r) r) : |f u| ≤ A * Real.exp (-b*s) := by
    simpa only [f, zero_mul, Real.exp_zero, one_mul] using
      weighted_entry_le (mul_nonneg hA (Real.exp_nonneg _)) (hfold u hu) I w hw
  let x := Real.exp (-(b/3)*s)
  have hx : 0 < x := Real.exp_pos _
  have hx₁ : x ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  let t := r/3*x
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t ≤ r/3 := mul_le_of_le_one_right (by positivity) hx₁
  have hi : Icc 0 (2*t) ⊆ Ioo (-r) r :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h := jets_le_of_small_values f ht (by linarith : t ≤ 1)
    (show 0 ≤ J+J*R by positivity) (mul_nonneg hA (Real.exp_nonneg _))
    (fun u hu => hfs u (hi hu)) (fun u hu => hfb u (hi hu)) (fun u hu => hfv u (hi hu)) j hj
  rw [he j (hj.trans (by decide)) 0 hzero] at h
  refine h.trans_eq ?_
  have hx₃ : Real.exp (-b*s) = x^3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hx₃]
  change 8 * (A*x^3) / t^2 + 20 * (J+J*R) * t =
    (8*A/(r/3)^2 + 20*(J+J*R)*(r/3))*x
  dsimp only [t]
  field_simp

end SigmaModel.DriftFoldingJets
