module

public import SigmaModel.Proofs.Hist.Trial.Ambient
public import SigmaModel.Proofs.Hist.Trial.JetFamily
public import SigmaModel.Proofs.Hist.Trial.Support

/-!
# p.cpt.history/smooth: the factors of the local weights (P2:L1510–1512, L1714–1724, L1760)

In ambient coordinates the local weight of a history is a product of a bounded number of factors.
Each factor is one of the attempt factors, an inverse Jacobian or a cutoff, read after a bounded
number of inverse maps. Their jets are bounded on unit vectors uniformly in the trial ratio and
in the marks, and their jets at a point are continuous in the trial ratio.
-/

@[expose] public section

open Set Filter SigmaModel.Compact SigmaModel.Hist
open scoped Topology

namespace SigmaModel.HistoryTrial

variable {X Y J : Type} {R n : ℕ} [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X]
  [DecidableEq Y] [Fintype J] [LinearOrder J]
  {d : StepData X Y (Site R R) J n} {f : TrialFactors d} {θ : ℝ}

/-- The ambient map of a map of states. -/
noncomputable def mapLift (T : State X Y n → State X Y n) :
    (X ⊕ Y → Amb n) → (X ⊕ Y → Amb n) := lift fun r => coords (T r)

/-- The ambient inverse map of an attempt. -/
noncomputable def psi (a : Attempt d.rules) : (X ⊕ Y → Amb n) → (X ⊕ Y → Amb n) :=
  mapLift fun r => (attemptMap a).symm r

/-- The ambient inverse of a list of attempts. -/
noncomputable def Phi (l : List (Attempt d.rules)) (u : X ⊕ Y → Amb n) : X ⊕ Y → Amb n :=
  l.foldl (fun v a => psi a v) u

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] in
theorem mapsTo_psi (a : Attempt d.rules) :
    MapsTo (psi a) (nonzero X Y n) (units X Y n) := fun u hu => by
  rw [psi, mapLift, lift_apply _ hu]
  exact coords_mem_units _

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] in
theorem Phi_spec (l : List (Attempt d.rules)) {u : X ⊕ Y → Amb n} (hu : u ∈ nonzero X Y n) :
    ∃ h : Phi l u ∈ nonzero X Y n, point (Phi l u) h = back l (point u hu) := by
  induction l generalizing u with
  | nil => exact ⟨hu, rfl⟩
  | cons a l ih =>
    have he : psi a u = coords ((attemptMap a).symm (point u hu)) := lift_apply _ hu
    obtain ⟨h, hp⟩ := ih (u := psi a u) (units_sub_nonzero (mapsTo_psi a hu))
    refine ⟨h, hp.trans ?_⟩
    have hq : point (psi a u) (units_sub_nonzero (mapsTo_psi a hu)) =
        (attemptMap a).symm (point u hu) := by
      apply coords_injective
      rw [eq_coords_of_units (mapsTo_psi a hu), he]
    rw [hq]
    rfl

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] in
theorem lift_Phi {F : Type*} [Zero F] (h : State X Y n → F) (l : List (Attempt d.rules))
    {u : X ⊕ Y → Amb n} (hu : u ∈ nonzero X Y n) :
    lift h (Phi l u) = h (back l (point u hu)) := by
  obtain ⟨hn, hp⟩ := Phi_spec l hu
  rw [lift_apply h hn, hp]

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] in
theorem Phi_mem_amb {D : Set (State X Y n)} (l : List (Attempt d.rules))
    {u : X ⊕ Y → Amb n} (hu : u ∈ nonzero X Y n) :
    Phi l u ∈ amb D ↔ back l (point u hu) ∈ D := by
  obtain ⟨hn, hp⟩ := Phi_spec l hu
  rw [mem_amb]
  exact ⟨fun ⟨_, h⟩ => hp ▸ h, fun h => ⟨hn, hp ▸ h⟩⟩

omit [NeZero R] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] in
theorem Phi_units (l : List (Attempt d.rules)) {u : X ⊕ Y → Amb n} (hu : u ∈ units X Y n) :
    Phi l u ∈ units X Y n := by
  induction l generalizing u with
  | nil => exact hu
  | cons a l ih => exact ih (mapsTo_psi a (units_sub_nonzero hu))

/-! ### The factors -/

/-- The kinds of factors of a local weight. -/
inductive Factor (d : StepData X Y (Site R R) J n) where
  | one
  | jac (a : Attempt d.rules)
  | dens (a : Attempt d.rules)
  | cut (w : X ⊕ Y)

noncomputable def val (f : TrialFactors d) (θ : ℝ) : Factor d → State X Y n → ℝ
  | .one => fun _ => 1
  | .jac a => jacf a
  | .dens a => dens f θ a
  | .cut w => d.cutoff w

/-- The factors of the local weight of a history, each with the attempts undone before it. -/
noncomputable def descr (g : d.Word) : List (Factor d × List (Attempt d.rules)) := by
  classical
  exact (List.ofFn fun i : Fin g.1.2.1.val =>
      (Factor.jac (g.attempt i), (g.attempts.drop (i.val + 1)).reverse)) ++
    (List.ofFn fun i : Fin g.1.2.1.val =>
      (if d.last g i then Factor.one else Factor.dens (g.attempt i),
        (g.attempts.drop i.val).reverse)) ++
    (d.cutoffsFor g).toList.map fun w => (Factor.cut w, g.attempts.reverse)

omit [NeZero R] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem lw_eq_prod (g : d.Word) (r : State X Y n) :
    lw f θ g r = ((descr g).map fun k => val f θ k.1 (back k.2 r)).prod := by
  classical
  unfold lw descr
  rw [List.map_append, List.map_append, List.prod_append, List.prod_append, List.map_ofFn,
    List.map_ofFn, List.prod_ofFn, List.prod_ofFn, List.map_map, Finset.prod_map_toList]
  congr 1
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  split <;> rfl

/-- The number of factors of the local weights of a collection is bounded. -/
noncomputable def factorCap (d : StepData X Y (Site R R) J n) : ℕ :=
  Fintype.card J * (2 * d.budget + Fintype.card (X ⊕ Y))

/-- All factors of the local weights of the members of a collection. -/
noncomputable def allDescr (γ : d.Collection) : List (Factor d × List (Attempt d.rules)) :=
  (memberList γ).flatMap descr

omit [NeZero R] [DecidableEq X] [DecidableEq Y] in
theorem length_allDescr (γ : d.Collection) : (allDescr γ).length ≤ factorCap d := by
  classical
  unfold allDescr factorCap
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (2 * d.budget + Fintype.card (X ⊕ Y))
    fun x hx => ?_).trans ?_
  · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
    have hb : g.1.2.1.val ≤ d.budget := Nat.le_of_lt_succ g.1.2.1.isLt
    have hc : (d.cutoffsFor g).card ≤ Fintype.card (X ⊕ Y) := Finset.card_le_univ _
    simp only [descr, List.length_append, List.length_ofFn, List.length_map,
      Finset.length_toList]
    omega
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (length_memberList γ)

omit [NeZero R] [DecidableEq X] [DecidableEq Y] in
theorem length_path {γ : d.Collection} {k : Factor d × List (Attempt d.rules)}
    (hk : k ∈ allDescr γ) : k.2.length ≤ d.budget := by
  classical
  obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hk
  have hb : g.attempts.length ≤ d.budget :=
    (List.length_ofFn).trans_le (Nat.le_of_lt_succ g.1.2.1.isLt)
  have hd : ∀ i, ((g.attempts.drop i).reverse).length ≤ d.budget := fun i => by
    rw [List.length_reverse, List.length_drop]
    omega
  unfold descr at hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
      exact hd _
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
      exact hd _
  · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
    simpa using hb

/-- The product of the local weights of a collection in ambient coordinates. -/
noncomputable def QQ (f : TrialFactors d) (θ : ℝ) (γ : d.Collection) (u : X ⊕ Y → Amb n) : ℝ :=
  ((allDescr γ).map fun k => lift (val f θ k.1) (Phi k.2 u)).prod

omit [NeZero R] [DecidableEq X] [DecidableEq Y] in
theorem QQ_apply (γ : d.Collection) {u : X ⊕ Y → Amb n} (hu : u ∈ nonzero X Y n) :
    QQ f θ γ u = ((memberList γ).map fun g => lw f θ g (point u hu)).prod := by
  unfold QQ allDescr
  have h : ∀ l : List d.Word,
      ((l.flatMap descr).map fun k => lift (val f θ k.1) (Phi k.2 u)).prod =
        (l.map fun g => lw f θ g (point u hu)).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons g l ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons,
        List.prod_cons, lw_eq_prod]
      congr 2
      exact List.map_congr_left fun k _ => lift_Phi _ _ hu
  exact h _

/-! ### Smoothness and bounds, uniformly in the ratio -/

section Props

variable {C c₀ cPath : ℝ} {Q : ℕ} (h : TrialHyp d f C Q c₀ cPath)
include h

theorem contDiffOn_psi (a : Attempt d.rules) :
    ContDiffOn ℝ (⊤ : ℕ∞) (psi a : (X ⊕ Y → Amb n) → _) (nonzero X Y n) := by
  rcases a with ⟨j, _ | m⟩
  · refine contDiffOn_unitDir.congr fun u hu => ?_
    rw [psi, mapLift, lift_apply _ hu]
    exact coords_point u hu
  · refine contDiffOn_pi.mpr fun z => ?_
    have hm := (h.1 1 (one_mem h)).2.maps j m z (((d.rules j).map m).symm) (Or.inr rfl)
    refine ContDiffOn.congr hm fun u hu => ?_
    rw [psi, mapLift, lift_apply _ hu]
    unfold normalizedExtension
    rw [dite_eq_left (mem_nonzero.mp hu)]
    rfl

theorem contDiffOn_Phi (l : List (Attempt d.rules)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Phi l : (X ⊕ Y → Amb n) → _) (nonzero X Y n) ∧
      MapsTo (Phi l : (X ⊕ Y → Amb n) → _) (nonzero X Y n) (nonzero X Y n) :=
  contDiffOn_listFold (fun a => contDiffOn_psi h a)
    (fun a => (mapsTo_psi a).mono_right units_sub_nonzero) l

theorem contDiffOn_val (hθ : θ ∈ trialRange) (b : Factor d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (lift (val f θ b)) (nonzero X Y n) := by
  have hone : ContDiffOn ℝ (⊤ : ℕ∞) (lift fun _ : State X Y n => (1 : ℝ)) (nonzero X Y n) :=
    contDiffOn_const.congr fun u hu => lift_apply _ hu
  have hcont : ∀ j, (f j).ContinuousJets := h.2.2
  cases b with
  | one => exact hone
  | jac a =>
    rcases a with ⟨j, _ | m⟩
    · exact hone
    · exact ((h.1 1 (one_mem h)).2.factors j m).2.2
  | dens a =>
    obtain ⟨D, hD⟩ := (hcont a.1).1 0
    rcases a with ⟨j, _ | m⟩
    · exact (hD θ hθ).1.1
    · exact ((hD θ hθ).2 m).1
  | cut w => exact ((base_props h).cutoff w).2.1

theorem jetBdd_psi :
    JetBdd (fun a : Attempt d.rules => (psi a : (X ⊕ Y → Amb n) → _))
      (fun _ => units X Y n) := by
  have h1 : JetBdd (fun _ : Unit => (mapLift id : (X ⊕ Y → Amb n) → _))
      (fun _ => units X Y n) :=
    jetBdd_finite isOpen_nonzero isCompact_units units_sub_nonzero fun _ =>
      contDiffOn_unitDir.congr fun u hu => (lift_apply _ hu).trans (coords_point u hu)
  have h2 : JetBdd (fun p : Σ j : J, (d.rules j).Mark =>
      (psi ⟨p.1, some p.2⟩ : (X ⊕ Y → Amb n) → _)) (fun _ => units X Y n) := by
    intro k
    obtain ⟨K, hK0, hK⟩ := (h.1 1 (one_mem h)).2.allOrders k
    refine ⟨Fintype.card (Fin k → X ⊕ Y) * K, fun p u hu => ?_⟩
    refine opNorm_le_single _ hK0.le fun I v hv => ?_
    refine (pi_norm_le_iff_of_nonneg hK0.le).mpr fun z => ?_
    have hun := units_sub_nonzero hu
    have hat : ContDiffAt ℝ (⊤ : ℕ∞) (psi ⟨p.1, some p.2⟩ : (X ⊕ Y → Amb n) → _) u :=
      (contDiffOn_psi h _).contDiffAt (isOpen_nonzero.mem_nhds hun)
    have hb := (((hK I v (point u hun) hv).2 p.1 p.2).2.2.2 z).2
    have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Y => Amb n)
      z).iteratedFDeriv_comp_left hat (i := k) (by exact_mod_cast le_top)
    have he : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Y => Amb n) z) ∘
        (psi ⟨p.1, some p.2⟩ : (X ⊕ Y → Amb n) → _) =ᶠ[𝓝 u]
        lift fun r => (joinState (((d.rules p.1).map p.2).symm r) z : Amb n) := by
      filter_upwards [isOpen_nonzero.mem_nhds hun] with w hw
      rw [Function.comp_apply, psi, mapLift, lift_apply _ hw, lift_apply _ hw]
      rfl
    have hval : (iteratedFDeriv ℝ k (psi ⟨p.1, some p.2⟩ : (X ⊕ Y → Amb n) → _) u
          fun i => Pi.single (I i) (v i)) z =
        vectorJet (fun r => (joinState (((d.rules p.1).map p.2).symm r) z : Amb n))
          (point u hun) I v := by
      have := DFunLike.congr_fun ((he.iteratedFDeriv ℝ k).eq_of_nhds.symm.trans hcomp)
        fun i => Pi.single (I i) (v i)
      refine this.symm.trans ?_
      conv_lhs => rw [← eq_coords_of_units hu]
      rfl
    rw [hval]
    exact hb
  refine jetBdd_of_cover h1 h2 fun a => ?_
  rcases a with ⟨j, _ | m⟩
  · exact Or.inl ⟨(), rfl, rfl⟩
  · exact Or.inr ⟨⟨j, m⟩, rfl, rfl⟩

theorem jetBdd_Phi (N : ℕ) :
    JetBdd (fun l : {l : List (Attempt d.rules) // l.length ≤ N} =>
      (Phi l.1 : (X ⊕ Y → Amb n) → _)) (fun _ => units X Y n) :=
  jetBdd_listFold isOpen_nonzero isCompact_units (fun a => contDiffOn_psi h a)
    (fun a => (mapsTo_psi a).mono_right units_sub_nonzero)
    (fun a => (mapsTo_psi a).mono_left units_sub_nonzero) units_sub_nonzero (jetBdd_psi h) N

theorem jetBdd_val :
    JetBdd (fun p : trialRange × Factor d => lift (val f p.1.1 p.2))
      (fun _ => units X Y n) := by
  intro k
  have hcont : ∀ j, (f j).ContinuousJets := h.2.2
  have hone : ∀ u ∈ units X Y n,
      ‖iteratedFDeriv ℝ k (lift fun _ : State X Y n => (1 : ℝ)) u‖ ≤ 1 := by
    intro u hu
    have he : lift (fun _ : State X Y n => (1 : ℝ)) =ᶠ[𝓝 u] fun _ => 1 := by
      filter_upwards [isOpen_nonzero.mem_nhds (units_sub_nonzero hu)] with w hw
      exact lift_apply _ hw
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    obtain ⟨M, hM⟩ := jetBdd_const (E := X ⊕ Y → Amb n) (fun _ : Unit => (1 : ℝ)) 1
      (fun _ => by simp) (fun _ => univ) k
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero]
      simp
    · rw [iteratedFDeriv_succ_const]
      simp
  obtain ⟨K, hK0, hK⟩ := (h.1 1 (one_mem h)).2.allOrders k
  choose D hD using fun j => (hcont j).1 k
  obtain ⟨E, hE⟩ := jetBdd_finite (f := fun w : X ⊕ Y => lift (d.cutoff w)) isOpen_nonzero
    (isCompact_units (X := X) (Y := Y) (n := n)) units_sub_nonzero
    (fun w => ((base_props h).cutoff w).2.1) k
  set D' := ∑ j, |D j| with hD'
  have hDj : ∀ j, D j ≤ D' := fun j => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  have hD0 : 0 ≤ D' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc0 : (0 : ℝ) ≤ Fintype.card (Fin k → X ⊕ Y) * K := mul_nonneg (Nat.cast_nonneg _) hK0.le
  refine ⟨1 + Fintype.card (Fin k → X ⊕ Y) * K + D' + |E|, fun ⟨θ, b⟩ u hu => ?_⟩
  have hE0 := abs_nonneg E
  cases b with
  | one => exact (hone u hu).trans (by linarith)
  | jac a =>
    rcases a with ⟨j, _ | m⟩
    · exact (hone u hu).trans (by linarith)
    · have hb : ‖iteratedFDeriv ℝ k (lift (d.invJac j m)) u‖ ≤
          Fintype.card (Fin k → X ⊕ Y) * K := by
        refine opNorm_le_single _ hK0.le fun I v hv => ?_
        have := ((hK I v (point u (units_sub_nonzero hu)) hv).2 j m).2.2.1
        rw [Real.norm_eq_abs]
        conv_lhs => rw [← eq_coords_of_units hu]
        exact this
      exact hb.trans (by linarith)
  | dens a =>
    have hb : ‖iteratedFDeriv ℝ k (lift (dens f θ.1 a)) u‖ ≤ D a.1 := by
      conv_lhs => rw [← eq_coords_of_units hu]
      rcases a with ⟨j, _ | m⟩
      · exact (hD j θ.1 θ.2).1.2 _ k le_rfl
      · exact ((hD j θ.1 θ.2).2 m).2 _ k le_rfl
    exact hb.trans ((hDj a.1).trans (by linarith))
  | cut w => exact (hE w u hu).trans ((le_abs_self E).trans (by linarith))

/-- The products of local weights have bounded jets, uniformly in the ratio. -/
theorem jetBdd_QQ :
    JetBdd (fun p : trialRange × d.Collection => QQ (n := n) f p.1.1 p.2)
      (fun _ => units X Y n) := by
  set κ := trialRange × {k : Factor d × List (Attempt d.rules) // k.2.length ≤ d.budget}
  have hφ : JetBdd (fun p : κ => lift (val f p.1.1 p.2.1.1) ∘ Phi p.2.1.2)
      (fun _ => units X Y n) :=
    JetBdd.comp (U := fun _ => nonzero X Y n) (V := fun _ => nonzero X Y n)
      (T := fun _ => units X Y n) (fun _ => isOpen_nonzero) (fun _ => isOpen_nonzero)
      (fun p => (contDiffOn_Phi h _).1) (fun p => contDiffOn_val h p.1.2 _)
      (fun p => (contDiffOn_Phi h _).2) (fun _ => units_sub_nonzero)
      (fun p u hu => Phi_units _ hu)
      ((jetBdd_val h).reindex fun p : κ => (p.1, p.2.1.1))
      ((jetBdd_Phi h d.budget).reindex fun p : κ => ⟨p.2.1.2, p.2.2⟩)
  have hprod := jetBdd_listProd (κ := κ) isOpen_nonzero
    (fun p => (contDiffOn_val h p.1.2 _).comp (contDiffOn_Phi h _).1 (contDiffOn_Phi h _).2)
    units_sub_nonzero hφ (factorCap d)
  have he := hprod.reindex fun p : trialRange × d.Collection =>
    (⟨(allDescr p.2).pmap (fun k hk => (p.1, ⟨k, hk⟩)) fun _ hk => length_path hk,
      List.length_pmap.trans_le (length_allDescr p.2)⟩ :
      {l : List κ // l.length ≤ factorCap d})
  have heq : (fun p : trialRange × d.Collection => QQ (n := n) f p.1.1 p.2) =
      fun p : trialRange × d.Collection => fun u =>
        (((allDescr p.2).pmap (fun k hk => ((p.1, ⟨k, hk⟩) : κ))
          fun _ hk => length_path hk).map fun q =>
            (lift (val f q.1.1 q.2.1.1) ∘ Phi q.2.1.2) u).prod := by
    funext p u
    unfold QQ
    rw [List.map_pmap]
    exact congrArg _ (List.pmap_eq_map (fun _ hk => length_path hk)).symm
  rw [heq]
  exact he

theorem contDiffOn_QQ (hθ : θ ∈ trialRange) (γ : d.Collection) :
    ContDiffOn ℝ (⊤ : ℕ∞) (QQ f θ γ) (nonzero X Y n) :=
  contDiffOn_listProd (φ := fun k : Factor d × List (Attempt d.rules) =>
      lift (val f θ k.1) ∘ Phi k.2) (U := nonzero X Y n)
    (fun k => (contDiffOn_val h hθ k.1).comp (contDiffOn_Phi h k.2).1 (contDiffOn_Phi h k.2).2)
    (allDescr γ)

theorem jetCont_QQ (γ : d.Collection) {v : X ⊕ Y → Amb n} (hv : v ∈ units X Y n) :
    JetCont (fun θ => QQ f θ γ) trialRange v := by
  have hvn := units_sub_nonzero hv
  have hsm : ∀ k : Factor d × List (Attempt d.rules), ∀ θ ∈ trialRange,
      ContDiffOn ℝ (⊤ : ℕ∞) (lift (val f θ k.1) ∘ Phi k.2) (nonzero X Y n) := fun k θ hθ =>
    (contDiffOn_val h hθ k.1).comp (contDiffOn_Phi h k.2).1 (contDiffOn_Phi h k.2).2
  refine jetCont_listProd (φ := fun (k : Factor d × List (Attempt d.rules)) θ =>
    lift (val f θ k.1) ∘ Phi k.2) isOpen_nonzero hvn (allDescr γ) hsm fun k _ => ?_
  refine JetCont.comp (h := fun θ => lift (val f θ k.1)) (g := fun _ => Phi k.2)
    isOpen_nonzero isOpen_nonzero hvn (fun _ _ => (contDiffOn_Phi h k.2).1)
    (fun θ hθ => contDiffOn_val h hθ k.1) (fun _ _ => (contDiffOn_Phi h k.2).2)
    (jetCont_const _ _ _) fun m => ?_
  rw [← eq_coords_of_units (Phi_units k.2 hv)]
  have hcont : ∀ j, (f j).ContinuousJets := h.2.2
  obtain ⟨b, l⟩ := k
  cases b with
  | one => simp only [val]; exact continuousOn_const
  | jac a => simp only [val]; exact continuousOn_const
  | cut w => simp only [val]; exact continuousOn_const
  | dens a =>
    rcases a with ⟨j, _ | mk⟩
    · exact ((hcont j).2 m _).1
    · exact ((hcont j).2 m _).2 mk

end Props

end SigmaModel.HistoryTrial
