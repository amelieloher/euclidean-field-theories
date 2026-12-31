module
public import SigmaModel.Proofs.Exp.PolynomialTerms.Load

/-! The enlarged polynomial supports are connected and have load bounded by
a constant times one plus the total displacement divided by the load scale (L1642–L1646). -/

public section

namespace SigmaModel.ExpPolynomialTerms

open Classical ObsLoads LocSiteSums

private theorem interval_reach' {A : Type} {R : A → A → Prop} [Std.Symm R]
    (f : ℤ → A) (a : ℤ)
    (h : ∀ k ∈ Finset.Ico (min 0 a) (max 0 a), R (f k) (f (k + 1))) :
    Relation.ReflTransGen R (f 0) (f a) := by
  have hf (k : ℤ) (hk : min 0 a ≤ k) (ht : k ≤ max 0 a) :
      Relation.ReflTransGen R (f (min 0 a)) (f k) := by
    induction k, hk using Int.leInduction with
    | base => rfl
    | succ k hk ih =>
      exact (ih (by omega)).tail (h k (Finset.mem_Ico.mpr ⟨hk, by omega⟩))
  let := Relation.ReflTransGen.stdSymm (r := R)
  exact (symm (hf 0 (min_le_left ..) (le_max_left ..))).trans
    (hf a (min_le_right ..) (le_max_right ..))

variable {G : Type} [AddCommGroup G] (T : Periods G)

private theorem norm_mono {v w : Lattice} (h : ∀ i, |v i| ≤ |w i|) :
    euclNorm v ≤ euclNorm w := by
  have hsq (i : Fin 2) : (v i : ℝ)^2 ≤ (w i : ℝ)^2 := by
    exact_mod_cast sq_le_sq.mpr (h i)
  exact Real.sqrt_le_sqrt (add_le_add (hsq 0) (hsq 1))

theorem ball_reach (c z : Lattice) (ρ : ℝ) (hz : z ∈ planeBall c ρ) :
    let B := (planeBall c ρ).image T.proj
    Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ T.Adj a b) (T.proj c) (T.proj z) := by
  let B := (planeBall c ρ).image T.proj
  let R : G → G → Prop := fun a b => a ∈ B ∧ b ∈ B ∧ T.Adj a b
  let : Std.Symm R := ⟨fun _ _ h => ⟨h.2.1,h.1, by
    obtain ⟨i,hi⟩ := h.2.2
    exact ⟨i,hi.symm⟩⟩⟩
  let v := z - c
  have hmem (w : Lattice) (hw : ∀ i, |w i| ≤ |v i|) : T.proj (c+w) ∈ B := by
    apply Finset.mem_image.mpr
    refine ⟨c+w, (ball_mem_iff ..).mpr ?_, rfl⟩
    rw [add_sub_cancel_left]
    exact (norm_mono hw).trans ((ball_mem_iff ..).mp hz)
  have hseg (i : Fin 2) (w : ℤ → Lattice) (hw : ∀ k, w (k+1) = w k + unitStep i)
      (hm : ∀ k, min 0 (v i) ≤ k → k ≤ max 0 (v i) → ∀ j, |w k j| ≤ |v j|) :
      Relation.ReflTransGen R (T.proj (c+w 0)) (T.proj (c+w (v i))) := by
    apply interval_reach' (R := R) (fun k => T.proj (c + w k)) (v i)
    intro k hk
    rw [Finset.mem_Ico] at hk
    refine ⟨hmem _ (hm _ hk.1 hk.2.le), hmem _ (hm _ (by omega) (by omega)),
      ⟨i, Or.inl ?_⟩⟩
    rw [hw, ← add_assoc, map_add, Periods.step]
  let a : ℤ → Lattice := fun k => ![k,0]
  let b : ℤ → Lattice := fun k => ![v 0,k]
  have ha := hseg 0 a (by intro k; ext i; fin_cases i <;> simp [a, unitStep]) (by
    intro k hl hu i
    fin_cases i
    · change min 0 (v 0) ≤ k at hl
      change k ≤ max 0 (v 0) at hu
      change |k| ≤ |v 0|
      exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans hl,
        hu.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
    · change |(0 : ℤ)| ≤ |v 1|
      simp)
  have hb := hseg 1 b (by intro k; ext i; fin_cases i <;> simp [b, unitStep]) (by
    intro k hl hu i
    fin_cases i
    · exact le_rfl
    · change min 0 (v 1) ≤ k at hl
      change k ≤ max 0 (v 1) at hu
      change |k| ≤ |v 1|
      exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans hl,
        hu.trans (max_le (abs_nonneg _) (le_abs_self _))⟩)
  have he₀ : a 0 = 0 := by ext i; fin_cases i <;> rfl
  have he₁ : a (v 0) = b 0 := rfl
  have he₂ : b (v 1) = v := by ext i; fin_cases i <;> rfl
  rw [he₀, add_zero, he₁] at ha
  rw [he₂, show c + v = z by dsimp [v]; abel] at hb
  exact ha.trans hb

variable {G' : Type} [AddCommGroup G'] {T' : Periods G'} {g : StepGrid}

theorem wide_connected {Q : Finset G} (hQ : T.Connected Q) (hg : g.IsLawful)
    (hc : T.IsCoarse g T') {M : ℕ} (hR : 8 ≤ 20 * (M : ℝ) / g.side + 3) :
    T'.Connected (wide g T' M 20 (blocksOf g T T' Q)) := by
  let P := blocksOf g T T' Q
  let B := wide g T' M 20 P
  let R : G' → G' → Prop := fun a b => a ∈ B ∧ b ∈ B ∧ T'.Adj a b
  let : Std.Symm R := ⟨fun _ _ h => ⟨h.2.1,h.1, by
    obtain ⟨i,hi⟩ := h.2.2
    exact ⟨i,hi.symm⟩⟩⟩
  have hb (Y : G') (hy : Y ∈ P) (z : Lattice)
      (hz : z ∈ planeBall (T'.lift Y) (20 * M / g.side + 3)) :
      Relation.ReflTransGen R Y (T'.proj z) := by
    have h := ball_reach T' (T'.lift Y) z _ hz
    dsimp only at h
    rw [T'.proj_lift] at h
    exact Relation.ReflTransGen.mono (fun a b h => ⟨Finset.mem_biUnion.mpr ⟨Y,hy,h.1⟩,
      Finset.mem_biUnion.mpr ⟨Y,hy,h.2.1⟩, h.2.2⟩) _ _ h
  have hlink (a b : G) (ha : a ∈ Q) (hadj : T.Adj a b) :
      Relation.ReflTransGen R (T.blockOf g T' a) (T.blockOf g T' b) := by
    have hd : (T.graphDist a b : ℝ) ≤ 1 := by
      have hh : T.graphDist a b ≤ 1 := by
        obtain ⟨i,hi | hi⟩ := hadj
        · rw [hi, ← stepNorm_unit i]
          exact ObsLoads.graphDist_le T (z := unitStep i) (by simp [Periods.step])
        · rw [ObsLoads.graphDist_symm, hi, ← stepNorm_unit i]
          exact ObsLoads.graphDist_le T (z := unitStep i) (by simp [Periods.step])
      exact_mod_cast hh
    have hside : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
    have hdist := block_dist_le T hg hc a b
    have hdiv : (T.graphDist a b : ℝ) / g.side ≤ 1 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hdist' : (T'.graphDist (T.blockOf g T' a) (T.blockOf g T' b) : ℝ) ≤ 8 := by
      linarith
    obtain ⟨z,hz,hn⟩ := ObsLoads.graphDist_witness T'
      (T.blockOf g T' a) (T.blockOf g T' b)
    have hY : T.blockOf g T' a ∈ P := Finset.mem_image_of_mem _ ha
    have hball : T'.lift (T.blockOf g T' a) + z ∈
        planeBall (T'.lift (T.blockOf g T' a)) (20 * M / g.side + 3) := by
      apply (ball_mem_iff ..).mpr
      rw [add_sub_cancel_left]
      exact (euclNorm_le_stepNorm _).trans (by rw [hn]; exact hdist'.trans hR)
    have hr := hb _ hY _ hball
    rw [map_add,T'.proj_lift,hz,add_sub_cancel] at hr
    exact hr
  have hpath (a b : G) (ha : a ∈ Q) (hb' : b ∈ Q) :
      Relation.ReflTransGen R (T.blockOf g T' a) (T.blockOf g T' b) := by
    have h := hQ a ha b hb'
    clear hb'
    induction h with
    | refl => rfl
    | @tail b c hab hbc ih =>
      have hb' : b ∈ Q := by
        cases hab with
        | refl => exact ha
        | tail _ h => exact h.1
      exact ih.trans (hlink b c hb' hbc.2)
  intro y hy z hz
  obtain ⟨Y,hY,hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨a,ha,ha'⟩ := Finset.mem_image.mp hy
  obtain ⟨Z,hZ,hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨b,hb',hb''⟩ := Finset.mem_image.mp hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hY
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hZ
  rw [← ha', ← hb'']
  have h₁ := hb _ (Finset.mem_image_of_mem (T.blockOf g T') hx) _ ha
  have h₂ := hb _ (Finset.mem_image_of_mem (T.blockOf g T') hw) _ hb'
  let := Relation.ReflTransGen.stdSymm (r := R)
  exact Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _
    ((symm h₁).trans ((hpath x w hx hw).trans h₂))

end SigmaModel.ExpPolynomialTerms

