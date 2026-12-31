module

public import SigmaModel.Statements.Stiff.Taylor
public import SigmaModel.Proofs.Grad.TaylorJetsZero.Energy

/-!
# The mixed jet of the incoming energy along a path, for `GradTaylorJetsZero`

P2:L3110–3128.  The mixed jet of `conditionalRemainder`, scaled by the weights of the
directions, is the jet of `energy` along `Setup.path`.  When one direction is a fine
coordinate at `x`, all terms not involving `x` drop out.
-/

public section

open Set Filter
open scoped Topology Matrix

namespace SigmaModel.GradTaylorJetsZero

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad

variable {g : Grid} {d : ℕ}

/-- The fine coordinates of one site as a linear map. -/
@[expose] noncomputable def siteCLM (x : g.X) : EuclidCoords g.X d →L[ℝ] Amb d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (x, a))

theorem siteCLM_apply (x : g.X) (z : EuclidCoords g.X d) : siteCLM x z = euclidSite z x := rfl

/-- The coordinates of `conditionalJet` as ambient variables of the energy. -/
@[expose] noncomputable def liftCLM : ((g.Y → Amb (d+1)) × EuclidCoords g.X d) →L[ℝ] Amb2 g d :=
  (ContinuousLinearMap.fst ℝ (g.Y → Amb (d+1)) (EuclidCoords g.X d)).prod
    ((ContinuousLinearMap.pi fun x => siteCLM x).comp
      (ContinuousLinearMap.snd ℝ (g.Y → Amb (d+1)) (EuclidCoords g.X d)))

theorem liftCLM_apply (p : (g.Y → Amb (d+1)) × EuclidCoords g.X d) :
    liftCLM p = (p.1, fun x => euclidSite p.2 x) := rfl

namespace Setup

variable {a B κ : ℝ} (S : Setup d a B κ)

/-- The direction of the `i`-th label in the coordinates of `conditionalJet`. -/
noncomputable def dir (i : Fin S.j) : (S.g.Y → Amb (d+1)) × EuclidCoords S.g.X d :=
  match S.I i with
  | .inl x => (0, fun c => if c.1 = x then (S.v i).1 c.2 else 0)
  | .inr Y => (Pi.single Y (S.v i).2, 0)

/-- The scaled directions. -/
noncomputable def dirCLM : (Fin S.j → ℝ) →L[ℝ] (S.g.Y → Amb (d+1)) × EuclidCoords S.g.X d :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin S.j => ℝ) i).smulRight
    (S.lam i • S.dir i)

theorem dirCLM_apply (t : Fin S.j → ℝ) : S.dirCLM t = ∑ i, t i • (S.lam i • S.dir i) := by
  simp [dirCLM]

theorem dirCLM_single (l : Fin S.j) : S.dirCLM (Pi.single l 1) = S.lam l • S.dir l := by
  rw [dirCLM_apply, Finset.sum_eq_single l]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem dir_coarse (i : Fin S.j) (Y : S.g.Y) :
    S.lam i • (S.dir i).1 Y = S.coarseDir Y i := by
  unfold dir coarseDir
  rcases h : S.I i with x | Y'
  · simp
  · by_cases hY : Y = Y'
    · subst hY
      simp
    · have : (Sum.inr Y' : S.g.X ⊕ S.g.Y) ≠ Sum.inr Y := fun e => hY (Sum.inr.inj e).symm
      simp [hY, this]

theorem dir_fine (i : Fin S.j) (y : S.g.X) :
    S.lam i • euclidSite (S.dir i).2 y = S.fineDir y i := by
  unfold dir fineDir
  rcases h : S.I i with x | Y'
  · by_cases hy : y = x
    · subst hy
      have he : euclidSite (fun c : S.g.X × Fin d => if c.1 = y then (S.v i).1 c.2 else 0) y =
          (S.v i).1 := by
        ext k
        simp [euclidSite]
      simp [he]
    · have he : euclidSite (fun c : S.g.X × Fin d => if c.1 = x then (S.v i).1 c.2 else 0) y =
          0 := by
        ext k
        simp [euclidSite, hy]
      have : (Sum.inl x : S.g.X ⊕ S.g.Y) ≠ Sum.inl y := fun e => hy (Sum.inl.inj e).symm
      simp [he, this]
  · have he : euclidSite (0 : EuclidCoords S.g.X d) y = 0 := by
      ext k
      simp [euclidSite]
    simp [he]

theorem lift_base : liftCLM (g := S.g) ((fun Y => (S.V Y : Amb (d+1))), 0) = basePoint S.V := by
  rw [liftCLM_apply]
  refine Prod.ext rfl (funext fun x => ?_)
  change euclidSite (0 : EuclidCoords S.g.X d) x = 0
  ext k
  simp [euclidSite]

theorem lift_dir (t : Fin S.j → ℝ) :
    liftCLM (((fun Y => (S.V Y : Amb (d+1))), 0) + S.dirCLM t) = S.path t := by
  rw [map_add, S.lift_base, dirCLM_apply, map_sum]
  refine Prod.ext (funext fun Y => ?_) (funext fun y => ?_)
  · rw [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
    change (S.V Y : Amb (d+1)) + ∑ i, (liftCLM (t i • (S.lam i • S.dir i))).1 Y =
      (S.V Y : Amb (d+1)) + ∑ i, t i • S.coarseDir Y i
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, ← S.dir_coarse]
    rfl
  · rw [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]
    change (0 : Amb d) + ∑ i, (liftCLM (t i • (S.lam i • S.dir i))).2 y =
      ∑ i, t i • S.fineDir y i
    rw [zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, ← S.dir_fine]
    rfl

theorem path_smooth : ContDiff ℝ 3 S.path := by
  unfold path
  fun_prop

end Setup

/-- Near the base point the incoming energy of `conditionalJet` is `energy`. -/
theorem eventually_incoming (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (hτ : 0 < D.tests.τ) (hE : Stiff.IsFrame (D.pred V) E)
    (hpred : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖) :
    ∀ᶠ p in 𝓝 (((fun Y => (V Y : Amb (d+1))), 0) :
        (g.Y → Amb (d+1)) × EuclidCoords g.X d),
      normalizedExtension (fun V' => conditionalRemainder D V E V' p.2) p.1 =
        energy D V E (liftCLM p) := by
  set p0 : (g.Y → Amb (d+1)) × EuclidCoords g.X d := ((fun Y => (V Y : Amb (d+1))), 0) with hp0
  have h0 : liftCLM p0 = basePoint V := by
    rw [liftCLM_apply]
    refine Prod.ext rfl (funext fun x => ?_)
    change euclidSite (0 : EuclidCoords g.X d) x = 0
    ext k
    simp [euclidSite]
  have ht : Tendsto (fun p => liftCLM (g := g) (d := d) p) (𝓝 p0) (𝓝 (basePoint V)) := by
    rw [← h0]
    exact (liftCLM (g := g) (d := d)).continuous.tendsto p0
  have h1 : ∀ᶠ p in 𝓝 p0, ∀ Y, p.1 Y ≠ 0 := by
    rw [eventually_all]
    intro Y
    have hc : ContinuousAt (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d => p.1 Y) p0 :=
      ((continuous_apply Y).comp continuous_fst).continuousAt
    exact hc.eventually_ne (norm_ne_zero_iff.mp (by
      change ‖(V Y : Amb (d+1))‖ ≠ 0
      simp))
  have h2 : ∀ᶠ p in 𝓝 p0, ∀ x, ‖euclidSite p.2 x‖ ≤ D.tests.τ / 32 := by
    rw [eventually_all]
    intro x
    have hc : ContinuousAt (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        ‖euclidSite p.2 x‖) p0 :=
      (((siteCLM (d := d) x).continuous.comp continuous_snd).norm).continuousAt
    have h : ‖euclidSite p0.2 x‖ < D.tests.τ / 32 := by
      have : euclidSite p0.2 x = 0 := by
        ext k
        simp [hp0, euclidSite]
      rw [this, norm_zero]
      positivity
    exact (hc.eventually_lt_const h).mono fun _ h => h.le
  have h3 := ht.eventually (eventually_frame D V E hE hpred)
  filter_upwards [h1, h2, h3] with p hW hz hf
  exact remainder_eq_energy D V E hE p.1 p.2 hτ hW hz hf.2.2.2

namespace Setup

variable {a B κ : ℝ} (S : Setup d a B κ)

/-- The scaled mixed jet is the jet of the energy along the path. -/
theorem jet_eq (hτ : 0 < S.D.tests.τ)
    (hsm : ContDiffAt ℝ 3 (energy S.D S.V S.E) (basePoint S.V)) :
    (∏ i, S.lam i) * conditionalJet (conditionalRemainder S.D S.V S.E) S.V 0 S.I S.v =
      iteratedFDeriv ℝ S.j (fun t => energy S.D S.V S.E (S.path t)) 0
        (fun l => Pi.single l 1) := by
  set p0 : (S.g.Y → Amb (d+1)) × EuclidCoords S.g.X d :=
    ((fun Y => (S.V Y : Amb (d+1))), 0) with hp0
  set Φ := fun p : (S.g.Y → Amb (d+1)) × EuclidCoords S.g.X d =>
    normalizedExtension (fun V' => conditionalRemainder S.D S.V S.E V' p.2) p.1 with hΦ
  have heq : Φ =ᶠ[𝓝 p0] fun p => energy S.D S.V S.E (liftCLM p) :=
    eventually_incoming S.D S.V S.E hτ S.hE S.hpred
  have h0 : p0 + S.dirCLM 0 = p0 := by simp
  have hΦs : ContDiffAt ℝ 3 Φ p0 := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ heq
    have hl : liftCLM p0 = basePoint S.V := S.lift_base
    rw [← hl] at hsm
    exact hsm.comp p0 liftCLM.contDiff.contDiffAt
  have hcont : ContinuousAt (fun t => p0 + S.dirCLM t) 0 :=
    (continuous_const.add S.dirCLM.continuous).continuousAt
  have htend : Tendsto (fun t => p0 + S.dirCLM t) (𝓝 0) (𝓝 p0) := by
    have h := hcont.tendsto
    rwa [h0] at h
  have hpath : (fun t => Φ (p0 + S.dirCLM t)) =ᶠ[𝓝 0]
      fun t => energy S.D S.V S.E (S.path t) := by
    filter_upwards [htend.eventually heq] with t ht
    rw [ht]
    exact congrArg _ (S.lift_dir t)
  have hle : (S.j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast S.hj
  have hs : ContDiffAt ℝ S.j Φ (p0 + S.dirCLM 0) := by
    rw [h0]
    exact hΦs.of_le hle
  rw [← (hpath.iteratedFDeriv ℝ S.j).eq_of_nhds,
    iteratedFDeriv_affine_apply p0 S.dirCLM 0 hs, h0]
  simp only [dirCLM_single]
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  unfold conditionalJet
  congr 2
  funext i
  unfold dir
  cases S.I i <;> rfl

theorem path_update_coarse {x : S.g.X} {l₀ : Fin S.j} (hl : S.I l₀ = Sum.inl x)
    (t : Fin S.j → ℝ) : (S.path (Function.update t l₀ 0)).1 = (S.path t).1 := by
  funext Y
  change _ + ∑ i, Function.update t l₀ 0 i • S.coarseDir Y i =
    _ + ∑ i, t i • S.coarseDir Y i
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = l₀
  · subst hi
    have : S.coarseDir Y i = 0 := by simp [coarseDir, hl]
    rw [this, smul_zero, smul_zero]
  · rw [Function.update_of_ne hi]

theorem path_update_fine {x : S.g.X} {l₀ : Fin S.j} (hl : S.I l₀ = Sum.inl x)
    (t : Fin S.j → ℝ) {y : S.g.X} (hy : y ≠ x) :
    (S.path (Function.update t l₀ 0)).2 y = (S.path t).2 y := by
  change ∑ i, Function.update t l₀ 0 i • S.fineDir y i = ∑ i, t i • S.fineDir y i
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = l₀
  · subst hi
    have : S.fineDir y i = 0 := by
      have h : (Sum.inl x : S.g.X ⊕ S.g.Y) ≠ Sum.inl y := fun e => hy (Sum.inl.inj e).symm
      simp [fineDir, hl, h]
    rw [this, smul_zero, smul_zero]
  · rw [Function.update_of_ne hi]

end Setup

section congr

variable (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
  {r r' : Amb2 g d} (h1 : r.1 = r'.1)

include h1 in
theorem pdir_congr (y : g.X) : pdir D y r = pdir D y r' := by
  unfold pdir predv
  rw [h1]

include h1 in
theorem spin_congr {y : g.X} (h2 : r.2 y = r'.2 y) : spin D V E y r = spin D V E y r' := by
  unfold spin kap fr
  rw [pdir_congr D h1, h2]

include h1 in
theorem pair_congr {y y' : g.X} (h2 : r.2 y = r'.2 y) (h3 : r.2 y' = r'.2 y') :
    pair D V E y y' r = pair D V E y y' r' := by
  have hv (z : g.X) : predv D z r = predv D z r' := by
    unfold predv
    rw [h1]
  unfold pair mu kap fr
  rw [pdir_congr D h1 y, pdir_congr D h1 y', hv y, hv y', h2, h3]

include h1 in
theorem obs_congr {Y : g.Y} (h : ∀ y, g.Q D.φ Y y = 0 ∨ r.2 y = r'.2 y) :
    obs D V E Y r = obs D V E Y r' := by
  have hb : bmean D V E Y r = bmean D V E Y r' := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases h y with h | h
    · rw [h, zero_smul, zero_smul]
    · rw [spin_congr D V E h1 h]
  unfold obs
  rw [hb, h1]

include h1 in
theorem coarsePart_congr : coarsePart D r = coarsePart D r' := by
  unfold coarsePart predv
  rw [h1]

end congr

/-- A jet with a fine direction at `x` only sees the remainder, the block term of the block
of `x`, the pairs through `x` and the area of `x`. -/
theorem jet_split {a B κ : ℝ} (S : Setup d a B κ) {x : S.g.X} {l₀ : Fin S.j}
    (hl : S.I l₀ = Sum.inl x) (hx : S.g.index x = S.X)
    (hQs : ∀ Y y, S.g.index y ≠ Y → S.g.Q S.D.φ Y y = 0)
    (hsm : ContDiffAt ℝ 3 (energy S.D S.V S.E) (basePoint S.V))
    (hsplit : ∀ᶠ r in 𝓝 (basePoint (d := d) S.V), energy S.D S.V S.E r =
      normalizedExtension (remainder S.D.incoming.K S.D.incoming.U)
          (fun y => spin S.D S.V S.E y r) +
        ∑ Y, obs S.D S.V S.E Y r +
        ∑ y, ∑ y', S.g.A S.D.φ S.D.incoming.K y y' * pair S.D S.V S.E y y' r +
        coarsePart S.D r + (∑ y, area y r) / (2 * S.D.b))
    (hrem : ContDiffAt ℝ 3 (fun t => normalizedExtension
      (remainder S.D.incoming.K S.D.incoming.U) (fun y => spin S.D S.V S.E y (S.path t))) 0)
    (hQ : ContDiffAt ℝ 3 (fun t => obs S.D S.V S.E S.X (S.path t) +
      ∑ y, ∑ y', if y = x ∨ y' = x then
        S.g.A S.D.φ S.D.incoming.K y y' * pair S.D S.V S.E y y' (S.path t) else 0) 0)
    (harea : ContDiffAt ℝ 3 (fun t => area x (S.path t)) 0) :
    iteratedFDeriv ℝ S.j (fun t => energy S.D S.V S.E (S.path t)) 0 (fun l => Pi.single l 1) =
      iteratedFDeriv ℝ S.j (fun t => normalizedExtension
        (remainder S.D.incoming.K S.D.incoming.U) (fun y => spin S.D S.V S.E y (S.path t))) 0
        (fun l => Pi.single l 1) +
      iteratedFDeriv ℝ S.j (fun t => obs S.D S.V S.E S.X (S.path t) +
        ∑ y, ∑ y', if y = x ∨ y' = x then
          S.g.A S.D.φ S.D.incoming.K y y' * pair S.D S.V S.E y y' (S.path t) else 0) 0
        (fun l => Pi.single l 1) +
      (2 * S.D.b)⁻¹ *
        iteratedFDeriv ℝ S.j (fun t => area x (S.path t)) 0 (fun l => Pi.single l 1) := by
  set f1 := fun t => normalizedExtension (remainder S.D.incoming.K S.D.incoming.U)
    (fun y => spin S.D S.V S.E y (S.path t)) with hf1
  set f2 := fun t => obs S.D S.V S.E S.X (S.path t) +
    ∑ y, ∑ y', if y = x ∨ y' = x then
      S.g.A S.D.φ S.D.incoming.K y y' * pair S.D S.V S.E y y' (S.path t) else 0 with hf2
  set f3 := fun t => (2 * S.D.b)⁻¹ • area x (S.path t) with hf3
  set H := fun t => ∑ Y ∈ Finset.univ.erase S.X, obs S.D S.V S.E Y (S.path t) +
    (∑ y, ∑ y', if y = x ∨ y' = x then 0 else
      S.g.A S.D.φ S.D.incoming.K y y' * pair S.D S.V S.E y y' (S.path t)) +
    coarsePart S.D (S.path t) +
    (∑ y ∈ Finset.univ.erase x, area y (S.path t)) / (2 * S.D.b) with hH
  have htend : Tendsto S.path (𝓝 0) (𝓝 (basePoint S.V)) := by
    have h := S.path_continuous.tendsto 0
    rwa [S.path_zero] at h
  have hdecomp : (fun t => energy S.D S.V S.E (S.path t)) =ᶠ[𝓝 0] (f1 + f2 + f3 + H) := by
    filter_upwards [htend.eventually hsplit] with t ht
    have h1 : ∑ Y, obs S.D S.V S.E Y (S.path t) = obs S.D S.V S.E S.X (S.path t) +
        ∑ Y ∈ Finset.univ.erase S.X, obs S.D S.V S.E Y (S.path t) :=
      (Finset.add_sum_erase _ (fun Y => obs S.D S.V S.E Y (S.path t))
        (Finset.mem_univ _)).symm
    have h2 : ∑ y, ∑ y', S.g.A S.D.φ S.D.incoming.K y y' * pair S.D S.V S.E y y' (S.path t) =
        (∑ y, ∑ y', if y = x ∨ y' = x then
          S.g.A S.D.φ S.D.incoming.K y y' * pair S.D S.V S.E y y' (S.path t) else 0) +
        ∑ y, ∑ y', if y = x ∨ y' = x then 0 else
          S.g.A S.D.φ S.D.incoming.K y y' * pair S.D S.V S.E y y' (S.path t) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      split <;> simp
    have h3 : ∑ y, area y (S.path t) =
        area x (S.path t) + ∑ y ∈ Finset.univ.erase x, area y (S.path t) :=
      (Finset.add_sum_erase _ (fun y => area y (S.path t)) (Finset.mem_univ _)).symm
    rw [ht, h1, h2, h3]
    simp only [Pi.add_apply, hf1, hf2, hf3, hH, smul_eq_mul]
    ring
  have hinv (t : Fin S.j → ℝ) : H t = H (Function.update t l₀ 0) := by
    have hc := (S.path_update_coarse hl t).symm
    have hfine (y : S.g.X) (hy : y ≠ x) :=
      (S.path_update_fine hl t hy).symm
    have e1 : ∑ Y ∈ Finset.univ.erase S.X, obs S.D S.V S.E Y (S.path t) =
        ∑ Y ∈ Finset.univ.erase S.X, obs S.D S.V S.E Y (S.path (Function.update t l₀ 0)) := by
      refine Finset.sum_congr rfl fun Y hY => obs_congr S.D S.V S.E hc fun y => ?_
      by_cases hy : y = x
      · left
        refine hQs Y y ?_
        rw [hy, hx]
        exact (Finset.ne_of_mem_erase hY).symm
      · exact Or.inr (hfine y hy)
    have e2 : (∑ y, ∑ y', if y = x ∨ y' = x then 0 else
          S.g.A S.D.φ S.D.incoming.K y y' * pair S.D S.V S.E y y' (S.path t)) =
        ∑ y, ∑ y', if y = x ∨ y' = x then 0 else
          S.g.A S.D.φ S.D.incoming.K y y' *
            pair S.D S.V S.E y y' (S.path (Function.update t l₀ 0)) := by
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      split
      · rfl
      · rename_i h
        rw [not_or] at h
        rw [pair_congr S.D S.V S.E hc (hfine y h.1) (hfine y' h.2)]
    have e3 : ∑ y ∈ Finset.univ.erase x, area y (S.path t) =
        ∑ y ∈ Finset.univ.erase x, area y (S.path (Function.update t l₀ 0)) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      unfold area
      rw [hfine y (Finset.ne_of_mem_erase hy)]
    simp only [hH]
    rw [e1, e2, e3, coarsePart_congr S.D hc]
  have hle : (S.j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast S.hj
  have h1 : ContDiffAt ℝ S.j f1 0 := hrem.of_le hle
  have h2 : ContDiffAt ℝ S.j f2 0 := hQ.of_le hle
  have h3 : ContDiffAt ℝ S.j f3 0 := (harea.of_le hle).const_smul _
  have h4 : ContDiffAt ℝ S.j H 0 := by
    have he : ContDiffAt ℝ 3 (fun t => energy S.D S.V S.E (S.path t)) 0 := by
      have h0 : basePoint S.V = S.path 0 := by
        rw [S.path_zero]
        rfl
      rw [h0] at hsm
      exact hsm.comp 0 S.path_smooth.contDiffAt
    have h := (he.of_le hle).sub ((h1.add h2).add h3)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hdecomp] with t ht
    simp only [Pi.add_apply] at ht ⊢
    rw [ht]
    ring
  have hH0 : iteratedFDeriv ℝ S.j H 0 (fun l => Pi.single l 1) = 0 :=
    deriv_eq_zero_of_indep l₀ h4 (Eventually.of_forall hinv) _ l₀ rfl
  have h12 : ContDiffAt ℝ S.j (f1 + f2) 0 := h1.add h2
  have h123 : ContDiffAt ℝ S.j (f1 + f2 + f3) 0 := h12.add h3
  rw [(hdecomp.iteratedFDeriv ℝ S.j).eq_of_nhds, iteratedFDeriv_add_apply h123 h4,
    iteratedFDeriv_add_apply h12 h3, iteratedFDeriv_add_apply h1 h2]
  simp only [add_apply]
  rw [hH0, add_zero]
  congr 1
  change iteratedFDeriv ℝ S.j ((2 * S.D.b)⁻¹ • fun t => area x (S.path t)) 0 _ = _
  rw [iteratedFDeriv_const_smul_apply (harea.of_le hle), smul_apply, smul_eq_mul]

end SigmaModel.GradTaylorJetsZero
