module

public import SigmaModel.Proofs.Hist.WordCount.TaggedJets
public import SigmaModel.Proofs.Hist.BirthRates.Moves
public import SigmaModel.Proofs.Moves.Bridge
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smoothness and jets of the local weight of a word (for `HistoryWordCount`, P2:L2033–2036)

A factor of the local weight is one of the pass, fail, Jacobian or cutoff factors read after a
word of inverse maps. Each inverse map moves a bounded number of coordinates, so one
composition costs a constant which does not depend on the volume. In the product at most nine
factors are differentiated.
-/

public section

open scoped Topology
open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryWordCount

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

/-- The ambient coordinates of a joint configuration. -/
private abbrev coords (r : State X Y n) : X ⊕ Y → Amb n := fun z => (joinState r z : Amb n)

/-- The function of the ambient coordinates whose derivatives are the jets of `h`. -/
private noncomputable abbrev lift (h : State X Y n → ℝ) : (X ⊕ Y → Amb n) → ℝ :=
  normalizedExtension (h ∘ splitState)

private abbrev chartAll (X Y : Type) (n : ℕ) : Set (X ⊕ Y → Amb n) :=
  ambientChart (Set.univ : Set (Config (X ⊕ Y) n))

omit [DecidableEq X] [DecidableEq Y] in
private theorem smoothOn_iff (h : State X Y n → ℝ) :
    SmoothOn h Set.univ ↔ ContDiffOn ℝ (⊤ : ℕ∞) (lift h) (chartAll X Y n) := Iff.rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem coords_mem (r : State X Y n) : coords r ∈ chartAll X Y n :=
  ambient_mem_chart (joinState r)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem extension_coords {E : Type*} [Zero E] (f : State X Y n → E)
    (r : State X Y n) : normalizedExtension (f ∘ splitState) (coords r) = f r :=
  CompactLocalCentres.normalizedExtension_coe (f ∘ splitState) (joinState r)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem exists_extension_eq {v : X ⊕ Y → Amb n} (hv : v ∈ chartAll X Y n) :
    ∃ r : State X Y n, (∀ z, (joinState r z : Amb n) = ‖v z‖⁻¹ • v z) ∧
      ∀ (E : Type) [Zero E] (f : State X Y n → E),
        normalizedExtension (f ∘ splitState) v = f r := by
  obtain ⟨h, -⟩ := hv
  refine ⟨splitState fun z => unitSpin (v z) (h z), fun z => ?_, fun E _ f => ?_⟩
  · rcases z with x | y <;> rfl
  · unfold normalizedExtension
    rw [dite_eq_left h]
    rfl

/-- A smooth factor with values at most `C` and jets of order at most nine at most `K`. -/
structure Factor (h : State X Y n → ℝ) (C K : ℝ) : Prop where
  smooth : SmoothOn h Set.univ
  val : ∀ r, |h r| ≤ C
  jets : ∀ r, ∀ l ≤ 9, ∀ (I : Fin l → X ⊕ Y) (v : Fin l → Amb n),
    (∀ i, ‖v i‖ ≤ 1) → |jointJet h r I v| ≤ K

theorem jointJet_zero (h : State X Y n → ℝ) (r : State X Y n) (I : Fin 0 → X ⊕ Y)
    (v : Fin 0 → Amb n) : jointJet h r I v = h r := by
  unfold jointJet jet
  rw [iteratedFDeriv_zero_apply]
  exact extension_coords h r

theorem factor_of_bounds {h : State X Y n → ℝ} {C K : ℝ} (hCK : C ≤ K)
    (hs : SmoothOn h Set.univ) (hv : ∀ r, |h r| ≤ C)
    (hj : ∀ r l, 1 ≤ l → l ≤ 9 → ∀ (I : Fin l → X ⊕ Y) (v : Fin l → Amb n),
      (∀ i, ‖v i‖ ≤ 1) → |jointJet h r I v| ≤ K) : Factor h C K := by
  refine ⟨hs, hv, fun r l hl I v hvn => ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · rw [jointJet_zero]
    exact (hv r).trans hCK
  · exact hj r l hl0 hl I v hvn

theorem factor_one {C K : ℝ} (hC : 1 ≤ C) (hCK : C ≤ K) :
    Factor (fun _ : State X Y n => (1 : ℝ)) C K := by
  have hsm : SmoothOn (fun _ : State X Y n => (1 : ℝ)) Set.univ := by
    rw [smoothOn_iff]
    refine (contDiffOn_const (c := (1 : ℝ))).congr fun v hv => ?_
    obtain ⟨r, -, hr⟩ := exists_extension_eq hv
    exact hr ℝ _
  refine factor_of_bounds hCK hsm (fun _ => by simpa using hC) fun r l hl _ I v _ => ?_
  have h : lift (fun _ : State X Y n => (1 : ℝ)) =ᶠ[𝓝 (coords r)] fun _ => 1 := by
    filter_upwards [isOpen_chart.mem_nhds (coords_mem r)] with v hv
    obtain ⟨s, -, hs⟩ := exists_extension_eq hv
    exact hs ℝ _
  have h0 : jointJet (fun _ : State X Y n => (1 : ℝ)) r I v = 0 := by
    change iteratedFDeriv ℝ l (lift fun _ : State X Y n => (1 : ℝ)) (coords r)
      (fun j => Pi.single (I j) (v j)) = 0
    rw [(h.iteratedFDeriv ℝ l).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega)]
    rfl
  rw [h0, abs_zero]
  linarith

/-! ### One inverse map -/

/-- The sites of the blocks of a moving set. -/
private def moved (d : StepData X Y (Site R R) J n) (j : J) : Finset (X ⊕ Y) :=
  Finset.univ.filter fun z => d.blockOf z ∈ (d.rules j).moving

/-- The radial normalization has no jet in the directions of another coordinate. -/
private theorem jet_normalize_eq_zero {Z : Type*} [Fintype Z] [DecidableEq Z] (z : Z)
    (x : Z → Amb n) (hx : x z ≠ 0) {s : ℕ} (I : Fin s → Z) (v : Fin s → Amb n)
    (h : ∃ j, I j ≠ z) :
    iteratedFDeriv ℝ s (fun y : Z → Amb n => ‖y z‖⁻¹ • y z) x
      (fun j => Pi.single (I j) (v j)) = 0 := by
  set f0 : Amb n → Amb n := fun a => ‖a‖⁻¹ • a
  have ho : IsOpen ({0}ᶜ : Set (Amb n)) := isOpen_compl_singleton
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f0 {0}ᶜ :=
    ((ContDiffOn.norm ℝ (f := fun a : Amb n => a) contDiffOn_id fun a ha => ha).inv
      fun a ha => norm_ne_zero_iff.2 ha).smul contDiffOn_id
  set P : (Z → Amb n) →L[ℝ] Amb n := ContinuousLinearMap.proj z with hP
  have hmem : P x ∈ ({0}ᶜ : Set (Amb n)) := hx
  have hop : IsOpen (P ⁻¹' {0}ᶜ) := ho.preimage P.continuous
  have e : iteratedFDeriv ℝ s (f0 ∘ P) x =
      (iteratedFDeriv ℝ s f0 (P x)).compContinuousLinearMap fun _ => P := by
    have hx' : x ∈ P ⁻¹' {0}ᶜ := hmem
    rw [← iteratedFDerivWithin_of_isOpen s hop hx',
      ← iteratedFDerivWithin_of_isOpen s ho hmem]
    exact P.iteratedFDerivWithin_comp_right hf ho.uniqueDiffOn hop.uniqueDiffOn hmem
      (WithTop.coe_le_coe.2 le_top)
  change iteratedFDeriv ℝ s (f0 ∘ P) x (fun j => Pi.single (I j) (v j)) = 0
  rw [e]
  obtain ⟨j, hj⟩ := h
  refine (iteratedFDeriv ℝ s f0 (P x)).map_coord_zero j ?_
  exact Pi.single_eq_of_ne (M := fun _ : Z => Amb n) (Ne.symm hj) (v j)

omit [DecidableEq X] [DecidableEq Y] in
private theorem card_moved_le {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hp : RuleProperties d C P c₀ cPath) (j : J) : (moved d j).card ≤ ⌊C⌋₊ * ⌊C⌋₊ := by
  classical
  have h1 : moved d j ⊆ (d.rules j).moving.biUnion fun x =>
      Finset.univ.filter fun z : X ⊕ Y => d.blockOf z = x := fun z hz => by
    simpa [moved] using hz
  refine (Finset.card_le_card h1).trans ?_
  refine (Finset.card_biUnion_le_card_mul _ _ ⌊C⌋₊ fun x _ => ?_).trans
    (Nat.mul_le_mul_right _ (Nat.le_floor (hp.moving j).2))
  exact Nat.le_floor (hp.blockSize x)

/-- The cost of one composition with an inverse map. -/
@[expose] noncomputable def compCost (C : ℝ) : ℝ := compConst 9 (⌊C⌋₊ * ⌊C⌋₊) C

theorem one_le_compCost {C : ℝ} (hC : 0 ≤ C) : 1 ≤ compCost C := one_le_compConst _ _ hC

variable {C c₀ cPath : ℝ} {P : ℕ}

theorem Factor.comp_symm (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    {h : State X Y n → ℝ} {D K : ℝ} (hh : Factor h D K) (j : J) (mark : (d.rules j).Mark) :
    Factor (fun r => h (((d.rules j).map mark).symm r)) D (compCost C * K) := by
  set T := ((d.rules j).map mark).symm with hT
  set Φ : (X ⊕ Y → Amb n) → X ⊕ Y → Amb n := fun q z =>
    normalizedExtension (fun p : Config (X ⊕ Y) n => (joinState (T (splitState p)) z : Amb n)) q
    with hΦ
  have hC : 1 ≤ C := hp.positive.1
  have hcomp : ∀ z, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Φ q z) (chartAll X Y n) := fun z =>
    hs.maps j mark z T (Or.inr rfl)
  have hΦs : ContDiffOn ℝ (⊤ : ℕ∞) Φ (chartAll X Y n) := contDiffOn_pi.2 hcomp
  have hΦv : ∀ v ∈ chartAll X Y n, ∀ r : State X Y n,
      (∀ (E : Type) [Zero E] (f : State X Y n → E),
        normalizedExtension (f ∘ splitState) v = f r) → Φ v = coords (T r) := by
    intro v _ r hr
    funext z
    exact hr (Amb n) fun r => (joinState (T r) z : Amb n)
  have hmaps : Set.MapsTo Φ (chartAll X Y n) (chartAll X Y n) := by
    intro v hv
    obtain ⟨r, -, hr⟩ := exists_extension_eq hv
    rw [hΦv v hv r hr]
    exact coords_mem _
  have heq : Set.EqOn (lift fun r => h (T r)) (lift h ∘ Φ) (chartAll X Y n) := by
    intro v hv
    obtain ⟨r, -, hr⟩ := exists_extension_eq hv
    rw [Function.comp_apply, hΦv v hv r hr]
    exact (hr ℝ fun r => h (T r)).trans (extension_coords h (T r)).symm
  have hsm : SmoothOn (fun r => h (T r)) Set.univ :=
    (((smoothOn_iff h).1 hh.smooth).comp hΦs hmaps).congr heq
  refine ⟨hsm, fun r => hh.val _, fun r l hl I v hv => ?_⟩
  set q := coords r with hq
  have hqU : q ∈ chartAll X Y n := coords_mem r
  have hnhds : chartAll X Y n ∈ 𝓝 q := isOpen_chart.mem_nhds hqU
  have hΦq : Φ q = coords (T r) := by
    funext z
    exact extension_coords (fun r => (joinState (T r) z : Amb n)) r
  have htop : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun k =>
    WithTop.coe_le_coe.2 le_top
  have hΦat : ∀ k : ℕ, ContDiffAt ℝ k Φ q := fun k => (hΦs.contDiffAt hnhds).of_le (htop k)
  have hzeq : ∀ (s : ℕ) (w : Fin s → X ⊕ Y → Amb n) (z : X ⊕ Y),
      iteratedFDeriv ℝ s Φ q w z = iteratedFDeriv ℝ s (fun q => Φ q z) q w := by
    intro s w z
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Y => Amb n)
      z).iteratedFDeriv_comp_left (hΦat s) le_rfl
    exact (congrArg (fun F => F w) h2).symm
  have hsupp : ∀ s, 1 ≤ s → s ≤ 9 → ∀ (I : Fin s → X ⊕ Y) (v : Fin s → Amb n),
      ∀ z ∉ moved d j, (∃ i, I i ≠ z) →
        iteratedFDeriv ℝ s Φ q (fun i => Pi.single (I i) (v i)) z = 0 := by
    intro s _ _ I v z hz hI
    have hz' : d.blockOf z ∉ (d.rules j).moving := fun h => hz (by simpa [moved] using h)
    have hev : (fun q => Φ q z) =ᶠ[𝓝 q] fun y => ‖y z‖⁻¹ • y z := by
      filter_upwards [hnhds] with y hy
      obtain ⟨s, hs1, hs2⟩ := exists_extension_eq hy
      rw [hΦv y hy s hs2, ← hs1 z]
      exact congrArg Subtype.val
        (HistoryBirthRates.symm_outside (hp.locality j) mark s z hz')
    rw [hzeq, (hev.iteratedFDeriv ℝ s).eq_of_nhds]
    refine jet_normalize_eq_zero z q (fun h0 => ?_) I v hI
    have h1 := norm_eq_of_mem_sphere (joinState r z)
    have h2 : (joinState r z : Amb n) = 0 := h0
    rw [h2] at h1
    simp at h1
  have hbound : ∀ s, 1 ≤ s → s ≤ 9 → ∀ (I : Fin s → X ⊕ Y) (v : Fin s → Amb n),
      (∀ i, ‖v i‖ ≤ 1) → ∀ z,
        ‖iteratedFDeriv ℝ s Φ q (fun i => Pi.single (I i) (v i)) z‖ ≤ C := by
    intro s h1 h9 I v hv z
    rw [hzeq]
    exact (hs.mapBound s I v r h1 (by omega) hv j mark z).2
  have hFat : ContDiffAt ℝ (9 : ℕ) (lift h) (Φ q) := by
    rw [hΦq]
    exact (((smoothOn_iff h).1 hh.smooth).contDiffAt
      (isOpen_chart.mem_nhds (coords_mem _))).of_le (htop 9)
  have hFb : ∀ l ≤ 9, ∀ (I : Fin l → X ⊕ Y) (v : Fin l → Amb n), (∀ i, ‖v i‖ ≤ 1) →
      ‖iteratedFDeriv ℝ l (lift h) (Φ q) (fun i => Pi.single (I i) (v i))‖ ≤ K := by
    intro l hl I v hv
    rw [hΦq]
    exact hh.jets (T r) l hl I v hv
  have hmain := norm_jet_comp_le (m := 9) (N := ⌊C⌋₊ * ⌊C⌋₊) (B := C) (K := K)
    (by linarith) (lift h) Φ q hFat (hΦat 9) (moved d j) (card_moved_le hp j) hsupp hbound hFb
    hl I v hv
  have hev : lift (fun r => h (T r)) =ᶠ[𝓝 q] (lift h ∘ Φ) :=
    Filter.eventuallyEq_of_mem hnhds heq
  change ‖iteratedFDeriv ℝ l (lift fun r => h (T r)) q (fun i => Pi.single (I i) (v i))‖ ≤ _
  rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds]
  exact hmain

/-- A factor read after a word of inverse attempts. -/
theorem Factor.comp_word (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    {h : State X Y n → ℝ} {D K : ℝ} (hK : 0 ≤ K) (hh : Factor h D K)
    (L : List (Attempt d.rules)) :
    Factor (fun r => h (L.foldl (fun z a => (attemptMap a).symm z) r)) D
      (compCost C ^ L.length * K) := by
  have hA : 1 ≤ compCost C := one_le_compCost (by linarith [hp.positive.1])
  induction L with
  | nil => simpa using hh
  | cons a L ih =>
    have hnn : 0 ≤ compCost C ^ L.length * K := mul_nonneg (pow_nonneg (by linarith) _) hK
    have e : compCost C ^ (a :: L).length * K =
        compCost C * (compCost C ^ L.length * K) := by
      rw [List.length_cons, pow_succ']
      ring
    rw [e]
    obtain ⟨j, o⟩ := a
    cases o with
    | none => exact ⟨ih.smooth, ih.val, fun r l hl I v hv =>
        (ih.jets r l hl I v hv).trans (le_mul_of_one_le_left hnn hA)⟩
    | some mark => exact ih.comp_symm hp hs j mark

/-! ### Products -/

theorem prod_factors {ι : Type*} [Fintype ι] (h : ι → State X Y n → ℝ) {C K : ℝ} (hC : 1 ≤ C)
    (hK : 1 ≤ K) (hh : ∀ i, Factor (h i) C K) :
    SmoothOn (fun r => ∏ i, h i r) Set.univ ∧
      ∀ r, ∀ m ≤ 9, ∀ (I : Fin m → X ⊕ Y) (v : Fin m → Amb n), (∀ i, ‖v i‖ ≤ 1) →
        |jointJet (fun r => ∏ i, h i r) r I v| ≤
          C ^ Fintype.card ι * (Fintype.card ι * K) ^ m := by
  have hsm : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (lift (h i)) (chartAll X Y n) := fun i =>
    (smoothOn_iff _).1 (hh i).smooth
  have heq : Set.EqOn (lift fun r => ∏ i, h i r) (fun v => ∏ i, lift (h i) v)
      (chartAll X Y n) := by
    intro v hv
    obtain ⟨r, -, hr⟩ := exists_extension_eq hv
    change lift (fun r => ∏ i, h i r) v = ∏ i, lift (h i) v
    rw [show lift (fun r => ∏ i, h i r) v = ∏ i, h i r from hr ℝ fun r => ∏ i, h i r]
    exact Finset.prod_congr rfl fun i _ => (hr ℝ (h i)).symm
  refine ⟨(contDiffOn_prod fun i _ => hsm i).congr heq, fun r m hm I v hv => ?_⟩
  set q := coords r with hq
  have hnhds : chartAll X Y n ∈ 𝓝 q := isOpen_chart.mem_nhds (coords_mem r)
  set D : Set (X ⊕ Y → Amb n) := {w | ∃ z, ∃ u : Amb n, ‖u‖ ≤ 1 ∧ w = Pi.single z u}
    with hD
  have hb : ∀ i ∈ Finset.univ, DirLe D q 9 (lift (h i)) C K := by
    intro i _ l hl w hw
    choose I' u hu hw' using hw
    have e : w = fun k => Pi.single (I' k) (u k) := funext hw'
    rw [e]
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · have h1 : ‖iteratedFDeriv ℝ 0 (lift (h i)) q (fun k => Pi.single (I' k) (u k))‖ =
          |jointJet (h i) r I' u| := rfl
      rw [h1, jointJet_zero, pow_zero, mul_one]
      exact (hh i).val r
    · refine ((hh i).jets r l hl I' u hu).trans ?_
      exact (le_self_pow₀ hK hl0.ne').trans (le_mul_of_one_le_left (pow_nonneg (by linarith) _) hC)
  have hmain := dirLe_prod D isOpen_chart (coords_mem r) 9 Finset.univ (fun i => lift (h i))
    (fun _ => C) (by linarith : (0 : ℝ) ≤ K) (fun i _ => hsm i) (fun _ _ => by linarith) hb
    m hm (fun k => Pi.single (I k) (v k)) fun k => ⟨I k, v k, hv k, rfl⟩
  have hev : lift (fun r => ∏ i, h i r) =ᶠ[𝓝 q] fun v => ∏ i, lift (h i) v :=
    Filter.eventuallyEq_of_mem hnhds heq
  rw [Finset.prod_const, Finset.card_univ] at hmain
  change ‖iteratedFDeriv ℝ m (lift fun r => ∏ i, h i r) q
    (fun k => Pi.single (I k) (v k))‖ ≤ _
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
  exact hmain

/-! ### The local weight -/

/-- P2:L2033–2036. The local weight of any word is smooth and its jets of order at most nine
are bounded by the number of its attempts and cutoffs. -/
theorem localWeight_jets (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (g : d.Word) :
    SmoothOn (d.localWeight g) Set.univ ∧
      ∀ r, ∀ m ≤ 9, ∀ (I : Fin m → X ⊕ Y) (v : Fin m → Amb n), (∀ i, ‖v i‖ ≤ 1) →
        |jointJet (d.localWeight g) r I v| ≤
          C ^ (2 * g.1.2.1.val + (d.cutoffsFor g).card) *
            (((2 * g.1.2.1.val + (d.cutoffsFor g).card : ℕ) : ℝ) *
              (compCost C ^ g.1.2.1.val * (C * d.b ^ P))) ^ m := by
  classical
  have hC : 1 ≤ C := hp.positive.1
  have hb : 1 ≤ d.b := hp.positive.2.1
  have hA : 1 ≤ compCost C := one_le_compCost (by linarith)
  set K0 := C * d.b ^ P with hK0
  have hCK : C ≤ K0 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hb)
  have h1K : 1 ≤ K0 := hC.trans hCK
  set ℓ := g.1.2.1.val with hℓ
  set K := compCost C ^ ℓ * K0 with hKdef
  have hlen : g.attempts.length = ℓ := by simp [Word.attempts, hℓ]
  have hword : ∀ h : State X Y n → ℝ, Factor h C K0 → ∀ L : List (Attempt d.rules),
      L.length ≤ ℓ → Factor (fun r => h (L.foldl (fun z a => (attemptMap a).symm z) r)) C K := by
    intro h hh L hL
    have h2 := hh.comp_word hp hs (by linarith) L
    exact ⟨h2.smooth, h2.val, fun r l hl I v hv => (h2.jets r l hl I v hv).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hL) (by linarith))⟩
  have hpre : ∀ h : State X Y n → ℝ, Factor h C K0 → ∀ i : ℕ,
      Factor (fun r => h (d.preTest g r i)) C K := by
    intro h hh i
    refine hword h hh _ ?_
    rw [List.length_reverse, List.length_drop, hlen]
    exact Nat.sub_le _ _
  have h1 : Factor (fun _ : State X Y n => (1 : ℝ)) C K :=
    factor_one hC (hCK.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hA)))
  -- the base factors
  have hinv : ∀ j mark, Factor (d.invJac j mark) C K0 := by
    intro j mark
    refine factor_of_bounds hCK (hs.factors j mark).2.2 (fun r => ?_)
      fun r l h1 h9 I v hv => ?_
    · have h := (hp.jacobian j mark).2.2 r
      rw [abs_of_pos h.1]
      exact h.2
    · exact (((hs.quantitative l I v r h1 h9 hv).2 j mark).2.2).trans hCK
  have hpass : ∀ j : J, Factor (d.rules j).pass C K0 := by
    intro j
    obtain ⟨mark⟩ : Nonempty (d.rules j).Mark := by
      have := (hp.normalized j).1
      exact MeasureTheory.nonempty_of_isProbabilityMeasure (d.rules j).reference
    refine factor_of_bounds hCK (hs.factors j mark).1 (fun r => ?_)
      fun r l h1 h9 I v hv => ?_
    · have h := (hp.normalized j).2.2.2.2.2.2.2.1 r
      rw [abs_of_nonneg h.1]
      exact h.2.trans hC
    · exact ((hs.quantitative l I v r h1 h9 hv).2 j mark).1
  have hfail : ∀ j mark, Factor (fun r => (d.rules j).fail (r, mark)) C K0 := by
    intro j mark
    refine factor_of_bounds hCK (hs.factors j mark).2.1 (fun r => ?_)
      fun r l h1 h9 I v hv => ?_
    · rw [abs_of_nonneg ((hp.normalized j).2.2.2.2.2.2.2.2.1 (r, mark))]
      exact hp.failBound j r mark
    · exact ((hs.quantitative l I v r h1 h9 hv).2 j mark).2.1
  have hcut : ∀ z, Factor (d.cutoff z) C K0 := by
    intro z
    refine factor_of_bounds hCK (hp.cutoff z).2.1 (fun r => ?_)
      fun r l h1 h9 I v hv => (hs.quantitative l I v r h1 h9 hv).1 z
    have h := (hp.cutoff z).2.2 r
    rw [abs_of_nonneg h.1]
    exact h.2.trans hC
  -- the factors of the local weight
  let jf : Fin ℓ → State X Y n → ℝ := fun i r =>
    match (g.attempt i).2 with
    | none => 1
    | some mark => d.invJac (g.attempt i).1 mark (d.preTest g r (i.val + 1))
  let df : Fin ℓ → State X Y n → ℝ := fun i r =>
    if d.last g i then 1 else d.attemptDensity g r i
  let cf : d.cutoffsFor g → State X Y n → ℝ := fun z r => d.cutoff z.1 (g.undo r)
  have hjf : ∀ i, Factor (jf i) C K := by
    intro i
    simp only [jf]
    rcases (g.attempt i).2 with _ | mark
    · exact h1
    · exact hpre _ (hinv _ mark) _
  have hdf : ∀ i, Factor (df i) C K := by
    intro i
    by_cases hl : d.last g i
    · have e : df i = fun _ => 1 := funext fun r => ite_eq_left hl
      rw [e]
      exact h1
    · have e : df i = fun r => d.attemptDensity g r i := funext fun r => ite_eq_right hl
      rw [e]
      unfold StepData.attemptDensity
      rcases (g.attempt i).2 with _ | mark
      · exact hpre _ (hpass _) _
      · exact hpre _ (hfail _ mark) _
  have hcf : ∀ z, Factor (cf z) C K := by
    intro z
    refine hword _ (hcut z.1) g.attempts.reverse ?_
    rw [List.length_reverse, hlen]
  set F : Fin ℓ ⊕ Fin ℓ ⊕ d.cutoffsFor g → State X Y n → ℝ := Sum.elim jf (Sum.elim df cf)
    with hF
  have hFF : ∀ k, Factor (F k) C K := by
    rintro (i | i | z)
    · exact hjf i
    · exact hdf i
    · exact hcf z
  have heq : d.localWeight g = fun r => ∏ k, F k r := by
    funext r
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
    unfold StepData.localWeight StepData.jacobian
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
    · refine Finset.prod_congr rfl fun i _ => ?_
      change _ = jf i r
      simp only [jf]
      rcases (g.attempt i).2 with _ | mark <;> rfl
    · exact Finset.prod_congr rfl fun i _ => rfl
    · exact (Finset.prod_coe_sort (d.cutoffsFor g) fun z => d.cutoff z (g.undo r)).symm
  have hcard : Fintype.card (Fin ℓ ⊕ Fin ℓ ⊕ d.cutoffsFor g) =
      2 * ℓ + (d.cutoffsFor g).card := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  have h := prod_factors F hC (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) h1K) hFF
  rw [hcard, ← heq] at h
  exact h

end SigmaModel.HistoryWordCount
