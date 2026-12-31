module

public import SigmaModel.Proofs.Exp.LargeStep.PlaceSymmetry
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.Grid.IndexSpread
import SigmaModel.Proofs.Obs.TorusStep.Grid
import SigmaModel.Proofs.Obs.EdgeLift.Forms
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# The endpoints read by Margins (L1345–L1350, L1397–L1405)
-/

public section

open scoped Matrix

namespace SigmaModel.Margins

open ObsTorus

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

theorem blockOf_project (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (z : Lattice) :
    X.T.blockOf X.g X.T' (X.T.proj z) = X.T'.proj (X.g.index z) := by
  have hp : X.T.proj (X.T.lift (X.T.proj z) - z) = 0 := by simp [X.T.proj_lift]
  obtain ⟨Y,hY,he⟩ := (hc _).mp hp
  change X.T'.proj (X.g.index (X.T.lift (X.T.proj z))) = _
  rw [show X.T.lift (X.T.proj z) = z + X.g.mat *ᵥ Y by rw [← he]; abel,
    hg.index_add, map_add, hY, add_zero]

theorem siteOf_parent (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (x : G) : ∃ k ∈ X.g.block, X.T.siteOf X.g X.T' (X.T.blockOf X.g X.T' x) k = x := by
  let z := X.T.lift x
  let a := X.g.index z
  let Y := X.T.blockOf X.g X.T' x
  have hY : X.T'.proj (X.T'.lift Y - a) = 0 := by
    rw [map_sub, X.T'.proj_lift]
    change X.T'.proj a - X.T'.proj a = 0
    exact sub_self _
  have hp := (hc _).mpr ⟨_,hY,rfl⟩
  refine ⟨z - X.g.mat *ᵥ a, ObsEnergy.offset_mem hg z, ?_⟩
  change X.T.proj (X.g.mat *ᵥ X.T'.lift Y + (z - X.g.mat *ᵥ a)) = x
  rw [show X.g.mat *ᵥ X.T'.lift Y + (z - X.g.mat *ᵥ a) =
    z + X.g.mat *ᵥ (X.T'.lift Y - a) by rw [Matrix.mulVec_sub]; abel, map_add, hp, add_zero]
  exact X.T.proj_lift x

theorem mem_sites_iff_parent (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (B : Finset G') (x : G) : x ∈ X.sites B ↔ X.T.blockOf X.g X.T' x ∈ B := by
  classical
  simp only [StepOn.sites, sitesOf, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨Y,hY,k,hk,rfl⟩
    unfold Periods.siteOf
    rw [blockOf_project X hg hc, show X.g.mat *ᵥ X.T'.lift Y + k =
      k + X.g.mat *ᵥ X.T'.lift Y by abel, hg.index_add,
      (ObsFold.mem_block hg _).mp hk, zero_add, X.T'.proj_lift]
    exact hY
  · intro h
    obtain ⟨k,hk,he⟩ := siteOf_parent X hg hc x
    exact ⟨_,h,k,hk,he⟩

theorem parent_adj (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (e : EdgeOf G) :
    let a := X.T.blockOf X.g X.T' e.1
    let b := X.T.blockOf X.g X.T' (X.T.tip e)
    a = b ∨ X.T'.Adj a b := by
  let z := X.T.lift e.1
  let w := z + unitStep e.2
  have hz : X.T.proj z = e.1 := X.T.proj_lift _
  have hw : X.T.proj w = X.T.tip e := by simp [w,z,Periods.tip,Periods.step,X.T.proj_lift]
  dsimp only
  rw [← hz, ← hw, blockOf_project X hg hc, blockOf_project X hg hc]
  let d := X.g.index w - X.g.index z
  have hd : stepNorm d ≤ 1 := hg.neighbour z e.2
  rcases eq_or_lt_of_le hd with h | h
  · obtain h | h | h | h := (ObsEdgeLift.stepNorm_eq_one d).mp h
    · right
      refine ⟨0,Or.inl ?_⟩
      change X.T'.proj (X.g.index w) = X.T'.proj (X.g.index z) + X.T'.proj (unitStep 0)
      rw [← map_add]
      congr 1
      exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
    · right
      refine ⟨0,Or.inr ?_⟩
      change X.T'.proj (X.g.index z) = X.T'.proj (X.g.index w) + X.T'.proj (unitStep 0)
      rw [← map_add]
      congr 1
      have h' : X.g.index w = -unitStep 0 + X.g.index z := sub_eq_iff_eq_add.mp h
      rw [h']
      abel
    · right
      refine ⟨1,Or.inl ?_⟩
      change X.T'.proj (X.g.index w) = X.T'.proj (X.g.index z) + X.T'.proj (unitStep 1)
      rw [← map_add]
      congr 1
      exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
    · right
      refine ⟨1,Or.inr ?_⟩
      change X.T'.proj (X.g.index z) = X.T'.proj (X.g.index w) + X.T'.proj (unitStep 1)
      rw [← map_add]
      congr 1
      have h' : X.g.index w = -unitStep 1 + X.g.index z := sub_eq_iff_eq_add.mp h
      rw [h']
      abel
  · have hz' : d = 0 := by
      have h' : stepNorm d = 0 := by omega
      unfold stepNorm at h'
      funext i
      fin_cases i
      · change d 0 = 0
        exact Int.natAbs_eq_zero.mp (by omega)
      · change d 1 = 0
        exact Int.natAbs_eq_zero.mp (by omega)
    left
    exact congrArg X.T'.proj (sub_eq_zero.mp hz').symm

private theorem norm_unit (i : Fin 2) : euclNorm (unitStep i) = 1 := by
  fin_cases i <;> norm_num [unitStep, euclNorm, Pi.single_apply]

private theorem norm_two (x : Lattice) : euclNorm (2 • x) = 2 * euclNorm x := by
  unfold euclNorm
  simp only [two_nsmul, Pi.add_apply, Int.cast_add]
  rw [show ∀ a b : ℝ, (a+a)^2 + (b+b)^2 = 4 * (a^2 + b^2) from by intros; ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]

private theorem place_bound (T : Periods G) (a b p : Lattice) (hp : T.proj p = 0) :
    T.placeDist a b ≤ euclNorm (a - b + 2 • p) / 2 := by
  unfold Periods.placeDist
  refine ciInf_le (f := fun z : {z : Lattice // T.proj z = 0} =>
    euclNorm (a - b + 2 • (z : Lattice)) / 2) ?_ ⟨p,hp⟩
  exact ⟨0, by rintro _ ⟨z,rfl⟩; exact div_nonneg (euclNorm_nonneg _) (by norm_num)⟩

private theorem place_move (T : Periods G) (a b c p : Lattice) (hp : T.proj p = 0) :
    T.placeDist a c ≤ euclNorm (a - b + 2 • p) / 2 + T.placeDist b c := by
  let : Nonempty {z : Lattice // T.proj z = 0} := ⟨⟨0,map_zero _⟩⟩
  rw [← sub_le_iff_le_add']
  unfold Periods.placeDist
  apply le_ciInf
  intro z
  rw [sub_le_iff_le_add']
  refine (place_bound T a c (p + z) (by simp [hp,z.2])).trans ?_
  rw [show a - c + 2 • (p + z.1) = (a - b + 2 • p) + (b - c + 2 • z.1) by abel]
  linarith [euclNorm_add_le (a - b + 2 • p) (b - c + 2 • z.1)]

private theorem centre_norm (g : StepGrid) (z Y : Lattice) :
    euclNorm (g.blockPlace Y - 2 • z) / 2 = g.centreDist z Y := by
  have h : euclNorm (g.blockPlace Y - 2 • z) = 2 * g.centreDist z Y := by
    unfold euclNorm StepGrid.centreDist StepGrid.blockPlace StepGrid.centre
    simp only [Pi.sub_apply, two_nsmul, Pi.add_apply, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat]
    have he (a b c : ℝ) : (a + 2*b - (c+c))^2 = 4*(c-(a/2+b))^2 := by ring
    rw [he,he,← mul_add,Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  rw [h]
  ring

private theorem site_near_centre (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (x y : G) (z : Lattice) (hz : X.T.proj z = y)
    (hxy : euclNorm (z - X.T.lift x) ≤ 1) :
    let o := X.T.blockOf X.g X.T' x
    ∃ p : Lattice, X.T.proj p = 0 ∧
      euclNorm (X.g.blockPlace (X.T'.lift o) - X.T.sitePlace y + 2 • p) / 2 ≤
        (X.g.side : ℝ) + 1 := by
  let k := X.g.index (X.T.lift x)
  let o := X.T.blockOf X.g X.T' x
  let d := X.T'.lift o - k
  have hd : X.T'.proj d = 0 := by
    change X.T'.proj (X.T'.lift o - k) = 0
    rw [map_sub,X.T'.proj_lift]
    change X.T'.proj k - X.T'.proj k = 0
    exact sub_self _
  let p := X.T.lift y - z - X.g.mat *ᵥ d
  have hp : X.T.proj p = 0 := by
    have h := (hc _).mpr ⟨d,hd,rfl⟩
    simp [p,map_sub,h,X.T.proj_lift,hz]
  refine ⟨p,hp,?_⟩
  have he : X.g.blockPlace (X.T'.lift o) - X.T.sitePlace y + 2 • p =
      X.g.blockPlace k - 2 • z := by
    funext i
    simp only [StepGrid.blockPlace, Periods.sitePlace, p, d, Matrix.mulVec_sub, two_nsmul,
      Pi.add_apply, Pi.sub_apply]
    ring
  rw [he, show X.g.blockPlace k - 2 • z =
      (X.g.blockPlace k - 2 • X.T.lift x) + 2 • (X.T.lift x - z) by abel]
  have htri := euclNorm_add_le (X.g.blockPlace k - 2 • X.T.lift x) (2 • (X.T.lift x - z))
  rw [norm_two, show euclNorm (X.T.lift x - z) = euclNorm (z - X.T.lift x) by
    rw [← ObsTorus.euclNorm_neg (z - X.T.lift x), neg_sub]] at htri
  have hcen := (IndexSpread.proof X.g hg (X.T.lift x) (X.T.lift x)).2.1
  have hcen' := centre_norm X.g (X.T.lift x) k
  change X.g.centreDist (X.T.lift x) k ≤ X.g.side at hcen
  linarith

theorem free_of_near_site {s : StepState n G G'} (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T') (hM : (X.g.side : ℝ) + 1 ≤ X.M)
    (x y : G) (z : Lattice) (hz : X.T.proj z = y)
    (hxy : euclNorm (z - X.T.lift x) ≤ 1)
    (hB : X.T.blockOf X.g X.T' y ∈ s.B)
    (hnear : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift (X.T.blockOf X.g X.T' x)))) :
    y ∈ X.free s.B s.m := by
  classical
  refine Finset.mem_filter.mpr ⟨(mem_sites_iff_parent X hg hc s.B y).2 hB,?_⟩
  intro h
  obtain ⟨j,hj,hj'⟩ := h
  obtain ⟨p,hp,hd⟩ := site_near_centre X hg hc x y z hz hxy
  apply hnear
  refine ⟨j,hj,?_⟩
  have ht := place_move X.T (X.g.blockPlace (X.T'.lift (X.T.blockOf X.g X.T' x)))
    (X.T.sitePlace y) (markPlace X.g X.T X.T' j) p hp
  change X.T.placeDist (X.T.sitePlace y) (markPlace X.g X.T X.T' j) ≤ 3 * X.M at hj'
  linarith

private theorem wide_adj (o Y : G') (h : Y = o ∨ X.T'.Adj o Y) :
    Y ∈ wide X.g X.T' X.M 1 {o} := by
  classical
  simp only [wide, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left,
    Finset.mem_image]
  have hnorm : (0 : ℝ) ≤ X.M / (X.g.side : ℝ) := by positivity
  obtain ⟨d,hd,hn⟩ : ∃ d, X.T'.proj (X.T'.lift o + d) = Y ∧ euclNorm d ≤ 1 := by
    rcases h with rfl | ⟨i, hi | hi⟩
    · exact ⟨0, by simp [X.T'.proj_lift],by simp [euclNorm]⟩
    · exact ⟨unitStep i,by simp [hi,Periods.step,X.T'.proj_lift], (norm_unit i).le⟩
    · refine ⟨-unitStep i,?_,by rw [euclNorm_neg,norm_unit]⟩
      rw [map_add,map_neg,X.T'.proj_lift,hi,Periods.step,add_neg_cancel_right]
  refine ⟨X.T'.lift o + d, ?_,hd⟩
  apply (mem_planeBall_norm _ _ _).mpr
  rw [add_sub_cancel_left]
  change euclNorm d ≤ 1 * (X.M : ℝ) / (X.g.side : ℝ) + 3
  rw [one_mul]
  exact hn.trans (by linarith only [hnorm])

theorem parent_mem_wide (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (e : EdgeOf G) (o : G') (h : X.T.blockOf X.g X.T' e.1 = o ∨
      X.T.blockOf X.g X.T' (X.T.tip e) = o) :
    X.T.blockOf X.g X.T' e.1 ∈ wide X.g X.T' X.M 1 {o} ∧
      X.T.blockOf X.g X.T' (X.T.tip e) ∈ wide X.g X.T' X.M 1 {o} := by
  have ha := parent_adj X hg hc e
  dsimp only at ha
  rcases h with h | h
  · rw [h] at ha ⊢
    exact ⟨wide_adj X o o (.inl rfl), wide_adj X o _ (ha.imp Eq.symm id)⟩
  · rw [h] at ha ⊢
    have hb : X.T.blockOf X.g X.T' e.1 = o ∨ X.T'.Adj o (X.T.blockOf X.g X.T' e.1) := by
      rcases ha with he | ⟨i,hi⟩
      · exact .inl he
      · exact .inr ⟨i,hi.symm⟩
    exact ⟨wide_adj X o _ hb,wide_adj X o o (.inl rfl)⟩

private theorem centre_coarseBond (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (o : G') (f : EdgeOf G') (h : o = f.1 ∨ o = X.T'.tip f) :
    X.T.placeDist (X.g.blockPlace (X.T'.lift o))
      (X.g.coarsePlace (X.T'.lift f.1,f.2)) ≤ X.g.side / 2 := by
  classical
  let a := X.T'.lift f.1
  let k : Lattice := if o = f.1 then 0 else unitStep f.2
  have hk : X.T'.proj (a + k) = o := by
    dsimp only [k]
    split_ifs with hh
    · simp [a,hh,X.T'.proj_lift]
    · rcases h with h | h
      · exact (hh h).elim
      · simp [a,h,Periods.tip,Periods.step,X.T'.proj_lift]
  let p := X.g.mat *ᵥ (a + k - X.T'.lift o)
  have hp : X.T.proj p = 0 := (hc _).mpr ⟨_,by simp [map_sub,hk,X.T'.proj_lift],rfl⟩
  refine (place_bound X.T _ _ p hp).trans ?_
  have he : X.g.blockPlace (X.T'.lift o) - X.g.coarsePlace (a,f.2) + 2 • p =
      X.g.mat *ᵥ (2 • k - unitStep f.2) := by
    have hEdge : edgePlace (a,f.2) = 2 • a + unitStep f.2 := by
      funext i
      simp [edgePlace]
    funext i
    simp only [StepGrid.blockPlace,StepGrid.coarsePlace,hEdge,p,Matrix.mulVec_add,
      Matrix.mulVec_sub,two_nsmul,Pi.add_apply,Pi.sub_apply]
    ring
  rw [he,norm_mat hg]
  dsimp only [k]
  split_ifs
  · rw [nsmul_zero,zero_sub,euclNorm_neg,norm_unit,mul_one]
  · rw [two_nsmul,add_sub_cancel_right,norm_unit,mul_one]

theorem parent_chord (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (s : StepState n G G') (o : G') (e : EdgeOf G)
    (ho : X.T.blockOf X.g X.T' e.1 = o ∨ X.T.blockOf X.g X.T' (X.T.tip e) = o)
    (hM : (X.g.side : ℝ) + 1 ≤ X.M) (hu : 0 < X.u')
    (hNear : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hGood : X.IsGood s (wide X.g X.T' X.M 1 {o})) :
    ‖(X.parent s.V (X.T.tip e) : Amb n) - X.parent s.V e.1‖ ≤ 4 * X.u' := by
  classical
  obtain ⟨ha,hb⟩ := parent_mem_wide X hg hc e o ho
  let a := X.T.blockOf X.g X.T' e.1
  let b := X.T.blockOf X.g X.T' (X.T.tip e)
  obtain h | ⟨i,h | h⟩ := parent_adj X hg hc e
  · change ‖(s.V b : Amb n) - s.V a‖ ≤ _
    change a = b at h
    rw [h,sub_self,norm_zero]
    positivity
  · let f : EdgeOf G' := (a,i)
    have hf : X.T'.tip f = b := h.symm
    have hm : f ∈ X.T'.bondsIn (wide X.g X.T' X.M 1 {o}) := by
      simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true,hf]
      exact ⟨ha,hb⟩
    have hm' : Sum.inr (Sum.inr f) ∉ s.m := by
      intro hj
      apply hNear
      refine ⟨_,hj,?_⟩
      have hd := centre_coarseBond X hg hc o f (by
        rcases ho with h | h
        · exact .inl h.symm
        · exact .inr (h.symm.trans hf.symm))
      exact hd.trans (by linarith)
    change ‖(s.V b : Amb n) - s.V a‖ ≤ _
    have hh := (hGood f hm hm').le
    simpa [Periods.diff,hf,f] using hh
  · let f : EdgeOf G' := (b,i)
    have hf : X.T'.tip f = a := h.symm
    have hm : f ∈ X.T'.bondsIn (wide X.g X.T' X.M 1 {o}) := by
      simp only [Periods.bondsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true,hf]
      exact ⟨hb,ha⟩
    have hm' : Sum.inr (Sum.inr f) ∉ s.m := by
      intro hj
      apply hNear
      refine ⟨_,hj,?_⟩
      have hd := centre_coarseBond X hg hc o f (by
        rcases ho with h | h
        · exact .inr (h.symm.trans hf.symm)
        · exact .inl h.symm)
      exact hd.trans (by linarith)
    change ‖(s.V b : Amb n) - s.V a‖ ≤ _
    have hh := (hGood f hm hm').le
    simpa [Periods.diff,hf,f,norm_sub_rev] using hh

theorem incident_free (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (s : StepState n G G') (o : G') (e : EdgeOf G)
    (ho : X.T.blockOf X.g X.T' e.1 = o ∨ X.T.blockOf X.g X.T' (X.T.tip e) = o)
    (hM : (X.g.side : ℝ) + 1 ≤ X.M)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hNear : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))) :
    e.1 ∈ X.free s.B s.m ∧ X.T.tip e ∈ X.free s.B s.m := by
  obtain ⟨ha,hb⟩ := parent_mem_wide X hg hc e o ho
  rcases ho with ho | ho
  · have hn : ¬ X.Near s.m 4
        (X.g.blockPlace (X.T'.lift (X.T.blockOf X.g X.T' e.1))) := by simpa only [ho] using hNear
    refine ⟨free_of_near_site X hg hc hM e.1 e.1 (X.T.lift e.1) (X.T.proj_lift _)
      (by simp [euclNorm]) (hB ha) hn, ?_⟩
    apply free_of_near_site X hg hc hM e.1 (X.T.tip e) (X.T.lift e.1 + unitStep e.2)
      (by simp [Periods.tip,Periods.step,X.T.proj_lift]) _ (hB hb) hn
    rw [add_sub_cancel_left,norm_unit]
  · have hn : ¬ X.Near s.m 4
        (X.g.blockPlace (X.T'.lift (X.T.blockOf X.g X.T' (X.T.tip e)))) := by
      simpa only [ho] using hNear
    refine ⟨?_,free_of_near_site X hg hc hM (X.T.tip e) (X.T.tip e) (X.T.lift (X.T.tip e))
      (X.T.proj_lift _) (by simp [euclNorm]) (hB hb) hn⟩
    apply free_of_near_site X hg hc hM (X.T.tip e) e.1 (X.T.lift (X.T.tip e) - unitStep e.2)
      (by simp [Periods.tip,Periods.step,X.T.proj_lift]) _ (hB ha) hn
    rw [show X.T.lift (X.T.tip e) - unitStep e.2 - X.T.lift (X.T.tip e) =
      -unitStep e.2 by abel,euclNorm_neg,norm_unit]

theorem central_free (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (s : StepState n G G') (o : G') (x : G) (hx : x ∈ X.sites {o})
    (hM : (X.g.side : ℝ) + 1 ≤ X.M)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hNear : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o))) :
    x ∈ X.free s.B s.m := by
  have hp := Finset.mem_singleton.mp ((mem_sites_iff_parent X hg hc {o} x).1 hx)
  apply free_of_near_site X hg hc hM x x (X.T.lift x) (X.T.proj_lift _) (by simp [euclNorm])
  · rw [hp]
    exact hB (wide_adj X o o (.inl rfl))
  · rwa [hp]

end SigmaModel.Margins
