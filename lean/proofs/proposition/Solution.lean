import Target
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

open Finset

/-- Every segment in the set can be extended a little at its first point. -/
def m316_RelOpen {d : ℕ} (C : Set (Pt316 d)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∃ e : ℝ, 0 < e ∧ x + e • (x - y) ∈ C

theorem m316_shrink {d : ℕ} {C : Set (Pt316 d)} (hC : Convex ℝ C) {z v : Pt316 d} {e t : ℝ}
    (hz : z ∈ C) (hv : z + e • v ∈ C) (ht : 0 ≤ t) (hte : t ≤ e) : z + t • v ∈ C := by
  rcases eq_or_lt_of_le (ht.trans hte) with h | h
  · have : t = 0 := by linarith
    simpa [this] using hz
  · have h1 : 0 ≤ t / e := by positivity
    have h2 : t / e ≤ 1 := (div_le_one h).2 hte
    have h3 := hC hz hv (sub_nonneg.2 h2) h1 (by ring)
    convert h3 using 1
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
      div_mul_cancel₀ _ h.ne']

/-- A relatively open convex set absorbs its directions at each of its points. -/
theorem m316_absorb {d : ℕ} {C : Set (Pt316 d)} (hC : Convex ℝ C) (ho : m316_RelOpen C) {z : Pt316 d}
    (hz : z ∈ C) {v : Pt316 d} (hv : v ∈ vectorSpan ℝ C) :
    ∃ e : ℝ, 0 < e ∧ z + e • v ∈ C ∧ z + e • (-v) ∈ C := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ hz] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y, hy, rfl⟩ := hv
    obtain ⟨e, he, h⟩ := ho z hz y hy
    refine ⟨min e 1, lt_min he one_pos, ?_, ?_⟩
    · refine m316_shrink hC (e := 1) hz ?_ (le_min he.le zero_le_one) (min_le_right _ _)
      simpa using hy
    · refine m316_shrink hC (e := e) hz ?_ (le_min he.le zero_le_one) (min_le_left _ _)
      simpa using h
  | zero => exact ⟨1, one_pos, by simpa using hz, by simpa using hz⟩
  | add u v _ _ hu hv =>
    obtain ⟨e, he, h1, h2⟩ := hu
    obtain ⟨e', he', h3, h4⟩ := hv
    have hm : 0 < min e e' := lt_min he he'
    have key : ∀ a b : Pt316 d, z + e • a ∈ C → z + e' • b ∈ C →
        z + (min e e' / 2) • (a + b) ∈ C := by
      intro a b ha hb
      have h5 := hC (m316_shrink hC hz ha hm.le (min_le_left _ _))
        (m316_shrink hC hz hb hm.le (min_le_right _ _)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert h5 using 1
      module
    refine ⟨min e e' / 2, by positivity, key u v h1 h3, ?_⟩
    rw [neg_add]
    exact key _ _ h2 h4
  | smul a v _ hv =>
    obtain ⟨e, he, h1, h2⟩ := hv
    rcases lt_trichotomy a 0 with h | h | h
    · refine ⟨e / (-a), div_pos he (neg_pos.2 h), ?_, ?_⟩
      · convert h2 using 2
        rw [smul_smul, smul_neg, ← neg_smul]
        congr 1
        have : a ≠ 0 := h.ne
        rw [div_neg, neg_mul, div_mul_cancel₀ _ this]
      · convert h1 using 2
        rw [← neg_smul, smul_smul]
        congr 1
        exact div_mul_cancel₀ _ (neg_ne_zero.2 h.ne)
    · subst h
      exact ⟨1, one_pos, by simpa using hz, by simpa using hz⟩
    · refine ⟨e / a, div_pos he h, ?_, ?_⟩
      · convert h1 using 2
        rw [smul_smul, div_mul_cancel₀ _ h.ne']
      · convert h2 using 2
        rw [← smul_neg, smul_smul, div_mul_cancel₀ _ h.ne']

/-- The points with a given coordinate. -/
def m316_slice {d : ℕ} (C : Set (Pt316 d)) (m : Fin d) (c : ℝ) : Set (Pt316 d) := {x | x ∈ C ∧ x m = c}

/-- Bounded convex sets that are compact or relatively open. -/
structure m316_Good {d : ℕ} (b : Bool) (C : Set (Pt316 d)) : Prop where
  convex : Convex ℝ C
  bounded : ∃ R : ℝ, ∀ x ∈ C, ∀ i, |x i| ≤ R
  compact : b = true → IsCompact C
  relopen : b = false → m316_RelOpen C

theorem m316_slice_good {d : ℕ} {b : Bool} {C : Set (Pt316 d)} (h : m316_Good b C) (m : Fin d) (c : ℝ) :
    m316_Good b (m316_slice C m c) where
  convex := by
    intro x hx y hy s t hs ht hst
    refine ⟨h.convex hx.1 hy.1 hs ht hst, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2, hy.2, ← add_mul, hst, one_mul]
  bounded := by
    obtain ⟨R, hR⟩ := h.bounded
    exact ⟨R, fun x hx => hR x hx.1⟩
  compact := fun hb =>
    (h.compact hb).inter_right (isClosed_eq (continuous_apply m) continuous_const)
  relopen := by
    intro hb x hx y hy
    obtain ⟨e, he, h1⟩ := h.relopen hb x hx.1 y hy.1
    refine ⟨e, he, h1, ?_⟩
    simp [hx.2, hy.2]

open Classical in
/-- The Euler characteristic of a set of one of the two kinds. -/
noncomputable def m316_chi {d : ℕ} (b : Bool) (C : Set (Pt316 d)) : ℤ :=
  if C = ∅ then 0 else if b = true then 1 else (-1) ^ Module.finrank ℝ (vectorSpan ℝ C)

theorem m316_chi_empty {d : ℕ} (b : Bool) : m316_chi b (∅ : Set (Pt316 d)) = 0 := by simp [m316_chi]

theorem m316_chi_true {d : ℕ} {C : Set (Pt316 d)} (h : C.Nonempty) : m316_chi true C = 1 := by
  simp [m316_chi, h.ne_empty]

theorem m316_chi_false {d : ℕ} {C : Set (Pt316 d)} (h : C.Nonempty) :
    m316_chi false C = (-1) ^ Module.finrank ℝ (vectorSpan ℝ C) := by
  simp [m316_chi, h.ne_empty]

/-- A slice in a direction that varies loses one dimension. -/
theorem m316_slice_dim {d : ℕ} {C : Set (Pt316 d)} (hC : Convex ℝ C) (ho : m316_RelOpen C) {m : Fin d}
    {x y : Pt316 d} (hx : x ∈ C) (hy : y ∈ C) (hxy : x m ≠ y m) {c : ℝ}
    (hs : (m316_slice C m c).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ C) = Module.finrank ℝ (vectorSpan ℝ (m316_slice C m c)) + 1 := by
  obtain ⟨z, hz⟩ := hs
  set W := vectorSpan ℝ C with hW
  let φ : W →ₗ[ℝ] ℝ := (LinearMap.proj m : Pt316 d →ₗ[ℝ] ℝ).domRestrict W
  have hφ : LinearMap.range φ = ⊤ := by
    have h1 : y - x ∈ W := vsub_mem_vectorSpan ℝ hy hx
    refine LinearMap.range_eq_top.2 fun t => ⟨(t / (y m - x m)) • ⟨y - x, h1⟩, ?_⟩
    have h2 : y m - x m ≠ 0 := sub_ne_zero.2 hxy.symm
    simp [φ, LinearMap.domRestrict_apply, div_mul_cancel₀ _ h2]
  have hker : vectorSpan ℝ (m316_slice C m c) = (LinearMap.ker φ).map W.subtype := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨p, hp, q, hq, rfl⟩
      refine Submodule.mem_map.2 ⟨⟨p - q, vsub_mem_vectorSpan ℝ hp.1 hq.1⟩, ?_, rfl⟩
      rw [LinearMap.mem_ker]
      simp [φ, LinearMap.domRestrict_apply, hp.2, hq.2]
    · rintro v hv
      obtain ⟨⟨v, hvW⟩, hv0, rfl⟩ := Submodule.mem_map.1 hv
      rw [LinearMap.mem_ker] at hv0
      have hv0 : v m = 0 := by simpa [φ, LinearMap.domRestrict_apply] using hv0
      obtain ⟨e, he, h1, -⟩ := m316_absorb hC ho hz.1 hvW
      have h2 : z + e • v ∈ m316_slice C m c := ⟨h1, by simp [hv0, hz.2]⟩
      have h3 := vsub_mem_vectorSpan ℝ h2 hz
      rw [vsub_eq_sub, add_sub_cancel_left] at h3
      have h4 := Submodule.smul_mem _ e⁻¹ h3
      rwa [smul_smul, inv_mul_cancel₀ he.ne', one_smul] at h4
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hφ, finrank_top, Module.finrank_self] at h1
  rw [hker, Submodule.finrank_map_subtype_eq]
  omega

theorem m316_between {d : ℕ} {C : Set (Pt316 d)} (hC : Convex ℝ C) {p q : Pt316 d} (hp : p ∈ C)
    (hq : q ∈ C) {m : Fin d} {c : ℝ} (h1 : p m ≤ c) (h2 : c ≤ q m) : (m316_slice C m c).Nonempty := by
  rcases eq_or_lt_of_le h1 with h | h
  · exact ⟨p, hp, h⟩
  · have h3 : 0 < q m - p m := by linarith
    refine ⟨((q m - c) / (q m - p m)) • p + ((c - p m) / (q m - p m)) • q,
      hC hp hq (div_nonneg (by linarith) h3.le) (div_nonneg (by linarith) h3.le) ?_, ?_⟩
    · field_simp
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring

/-- The characteristic of a set is the sum of the jumps of the characteristics of its slices. -/
theorem m316_jumps {d : ℕ} {b : Bool} {C : Set (Pt316 d)} (h : m316_Good b C) (m : Fin d) :
    ∃ X₀ : Finset ℝ, ∀ X : Finset ℝ, X₀ ⊆ X → ∀ e : ℝ, 0 < e →
      (∀ x ∈ X, ∀ y ∈ X, x < y → x + e < y) →
      ∑ c ∈ X, (m316_chi b (m316_slice C m c) - m316_chi b (m316_slice C m (c + e))) = m316_chi b C := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, fun X _ e _ _ => ?_⟩
    have : ∀ c, m316_slice (∅ : Set (Pt316 d)) m c = ∅ := fun c => by ext x; simp [m316_slice]
    simp [this, m316_chi_empty]
  -- it suffices to find one jump
  have jump : ∀ (a : ℝ) (X : Finset ℝ) (e : ℝ), a ∈ X →
      (∀ c ∈ X, m316_chi b (m316_slice C m c) - m316_chi b (m316_slice C m (c + e)) = if c = a then m316_chi b C else 0) →
      ∑ c ∈ X, (m316_chi b (m316_slice C m c) - m316_chi b (m316_slice C m (c + e))) = m316_chi b C := by
    intro a X e ha hX
    rw [Finset.sum_congr rfl hX, Finset.sum_ite_eq' X a, ite_eq_left ha]
  have hempty : ∀ c, ¬ (m316_slice C m c).Nonempty → m316_chi b (m316_slice C m c) = 0 := by
    intro c hc
    rw [Set.not_nonempty_iff_eq_empty.1 hc, m316_chi_empty]
  cases b with
  | true =>
    have hcomp := h.compact rfl
    obtain ⟨p, hp, hpm⟩ := hcomp.exists_isMinOn hne (continuous_apply m).continuousOn
    obtain ⟨q, hq, hqm⟩ := hcomp.exists_isMaxOn hne (continuous_apply m).continuousOn
    have hiff : ∀ c, (m316_slice C m c).Nonempty ↔ p m ≤ c ∧ c ≤ q m := by
      intro c
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hpm hz, hqm hz⟩
      · rintro ⟨h1, h2⟩
        exact m316_between h.convex hp hq h1 h2
    have hv : ∀ c, m316_chi true (m316_slice C m c) = if p m ≤ c ∧ c ≤ q m then 1 else 0 := by
      intro c
      split_ifs with hc
      · exact m316_chi_true ((hiff c).2 hc)
      · exact hempty c fun h' => hc ((hiff c).1 h')
    refine ⟨{p m, q m}, fun X hX e he hgap => jump (q m) X e (hX (by simp)) fun c hc => ?_⟩
    have hpX : p m ∈ X := hX (by simp)
    have hqX : q m ∈ X := hX (by simp)
    have hpq : p m ≤ q m := hpm hq
    rw [hv, hv, m316_chi_true hne]
    rcases lt_trichotomy c (q m) with h1 | h1 | h1
    · have h2 := hgap c hc _ hqX h1
      rw [ite_eq_right (c := c = q m) h1.ne]
      rcases lt_or_ge c (p m) with h3 | h3
      · have h4 := hgap c hc _ hpX h3
        rw [ite_eq_right (by rintro ⟨h, -⟩; linarith), ite_eq_right (by rintro ⟨h, -⟩; linarith)]
        rfl
      · rw [ite_eq_left ⟨h3, h1.le⟩, ite_eq_left ⟨by linarith, h2.le⟩]
        rfl
    · subst h1
      rw [ite_eq_left ⟨hpq, le_rfl⟩, ite_eq_right (by rintro ⟨-, h⟩; linarith), ite_eq_left rfl]
      rfl
    · rw [ite_eq_right (c := c = q m) h1.ne', ite_eq_right (by rintro ⟨-, h⟩; linarith),
        ite_eq_right (by rintro ⟨-, h⟩; linarith)]
      rfl
  | false =>
    have ho := h.relopen rfl
    by_cases hconst : ∀ x ∈ C, ∀ y ∈ C, x m = y m
    · obtain ⟨p, hp⟩ := hne
      have hs : m316_slice C m (p m) = C := by
        ext x
        exact ⟨fun hx => hx.1, fun hx => ⟨hx, hconst x hx p hp⟩⟩
      have hs' : ∀ c, c ≠ p m → m316_chi false (m316_slice C m c) = 0 := by
        intro c hc
        refine hempty c ?_
        rintro ⟨x, hx, rfl⟩
        exact hc (hconst x hx p hp)
      refine ⟨{p m}, fun X hX e he hgap => jump (p m) X e (hX (by simp)) fun c hc => ?_⟩
      have hpX : p m ∈ X := hX (by simp)
      have h1 : c + e ≠ p m := by
        rcases lt_trichotomy c (p m) with h1 | h1 | h1
        · exact (hgap c hc _ hpX h1).ne
        · intro h; linarith
        · intro h; linarith
      rw [hs' _ h1, sub_zero]
      split_ifs with h2
      · rw [h2, hs]
      · exact hs' c h2
    · push Not at hconst
      obtain ⟨x, hx, y, hy, hxy⟩ := hconst
      obtain ⟨R, hR⟩ := h.bounded
      set I : Set ℝ := (fun z : Pt316 d => z m) '' C with hI
      have hIne : I.Nonempty := hne.image _
      have hIb : BddBelow I := ⟨-R, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hR z hz m)).1⟩
      have hIa : BddAbove I := ⟨R, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hR z hz m)).2⟩
      have hiff : ∀ c, (m316_slice C m c).Nonempty ↔ sInf I < c ∧ c < sSup I := by
        intro c
        constructor
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨w, hw, hwz⟩ : ∃ w ∈ C, w m ≠ z m := by
            by_cases h1 : x m = z m
            · exact ⟨y, hy, fun h2 => hxy (h1.trans h2.symm)⟩
            · exact ⟨x, hx, h1⟩
          obtain ⟨e, he, h1, h2⟩ := m316_absorb h.convex ho hz (vsub_mem_vectorSpan ℝ hw hz)
          have h3 := csInf_le hIb ⟨_, h1, rfl⟩
          have h4 := csInf_le hIb ⟨_, h2, rfl⟩
          have h5 := le_csSup hIa ⟨_, h1, rfl⟩
          have h6 := le_csSup hIa ⟨_, h2, rfl⟩
          simp only [vsub_eq_sub, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply,
            smul_eq_mul] at h3 h4 h5 h6
          rcases lt_or_gt_of_ne hwz with h7 | h7
          · have h8 : 0 < e * (z m - w m) := mul_pos he (by linarith)
            constructor <;> nlinarith
          · have h8 : 0 < e * (w m - z m) := mul_pos he (by linarith)
            constructor <;> nlinarith
        · rintro ⟨h1, h2⟩
          obtain ⟨_, ⟨p, hp, rfl⟩, h3⟩ := exists_lt_of_csInf_lt hIne h1
          obtain ⟨_, ⟨q, hq, rfl⟩, h4⟩ := exists_lt_of_lt_csSup hIne h2
          exact m316_between h.convex hp hq h3.le h4.le
      have hv : ∀ c, m316_chi false (m316_slice C m c) =
          if sInf I < c ∧ c < sSup I then -m316_chi false C else 0 := by
        intro c
        split_ifs with hc
        · have h1 := (hiff c).2 hc
          rw [m316_chi_false h1, m316_chi_false hne, m316_slice_dim h.convex ho hx hy hxy h1, pow_succ]
          ring
        · exact hempty c fun h' => hc ((hiff c).1 h')
      have hlt : sInf I < sSup I := by
        have := (hiff (x m)).1 ⟨x, hx, rfl⟩
        exact this.1.trans this.2
      refine ⟨{sInf I, sSup I}, fun X hX e he hgap => jump (sInf I) X e (hX (by simp))
        fun c hc => ?_⟩
      have hpX : sInf I ∈ X := hX (by simp)
      have hqX : sSup I ∈ X := hX (by simp)
      rw [hv, hv]
      rcases lt_trichotomy c (sInf I) with h1 | h1 | h1
      · have h2 := hgap c hc _ hpX h1
        rw [ite_eq_right (c := c = sInf I) h1.ne, ite_eq_right (by rintro ⟨h, -⟩; linarith),
          ite_eq_right (by rintro ⟨h, -⟩; linarith)]
        rfl
      · have h2 := hgap c hc _ hqX (h1 ▸ hlt)
        rw [ite_eq_left (c := c = sInf I) h1, ite_eq_right (by rintro ⟨h, -⟩; linarith),
          ite_eq_left ⟨by linarith, h2⟩]
        ring
      · rw [ite_eq_right (c := c = sInf I) h1.ne']
        rcases lt_or_ge c (sSup I) with h3 | h3
        · have h2 := hgap c hc _ hqX h3
          rw [ite_eq_left ⟨h1, h3⟩, ite_eq_left ⟨by linarith, h2⟩, sub_self]
        · rw [ite_eq_right (by rintro ⟨-, h⟩; linarith), ite_eq_right (by rintro ⟨-, h⟩; linarith)]
          rfl

theorem m316_exists_gap (X : Finset ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ x ∈ X, ∀ y ∈ X, x < y → x + e < y := by
  classical
  have key : ∀ P : Finset (ℝ × ℝ), (∀ p ∈ P, p.1 < p.2) →
      ∃ e : ℝ, 0 < e ∧ ∀ p ∈ P, p.1 + e < p.2 := by
    intro P
    induction P using Finset.induction_on with
    | empty => intro _; exact ⟨1, one_pos, by simp⟩
    | insert q P _ ih =>
      intro hP
      obtain ⟨e, he, h⟩ := ih fun p hp => hP p (Finset.mem_insert_of_mem hp)
      have hq := hP q (Finset.mem_insert_self _ _)
      refine ⟨min e ((q.2 - q.1) / 2), lt_min he (by linarith), fun p hp => ?_⟩
      have h1 := min_le_left e ((q.2 - q.1) / 2)
      have h2 := min_le_right e ((q.2 - q.1) / 2)
      rcases Finset.mem_insert.1 hp with rfl | hp
      · linarith
      · linarith [h p hp]
  obtain ⟨e, he, h⟩ := key ((X ×ˢ X).filter fun p => p.1 < p.2) (by simp)
  exact ⟨e, he, fun x hx y hy hxy => h (x, y) (by simp [hx, hy, hxy])⟩

open Classical in
/-- A linear relation between indicators gives the same relation between characteristics. -/
theorem m316_chi_relation {d : ℕ} {ι : Type} [Fintype ι] (e : ι → ℤ) (b : ι → Bool) (m : ℕ) :
    ∀ C : ι → Set (Pt316 d), (∀ i, m316_Good (b i) (C i)) →
      (∀ i j, ∀ x ∈ C i, ∀ y ∈ C j, ∀ k : Fin d, m ≤ k.val → x k = y k) →
      (∀ x, ∑ i, (if x ∈ C i then e i else 0) = 0) → ∑ i, e i * m316_chi (b i) (C i) = 0 := by
  induction m with
  | zero =>
    intro C _ hagree hsum
    by_cases hne : ∃ i, (C i).Nonempty
    · obtain ⟨i₀, p, hp⟩ := hne
      rw [← hsum p]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases (C i).eq_empty_or_nonempty with h | h
      · rw [h, m316_chi_empty]
        simp
      · have h1 : C i = {p} := by
          obtain ⟨q, hq⟩ := h
          ext x
          constructor
          · intro hx
            exact funext fun k => hagree i i₀ x hx p hp k (Nat.zero_le _)
          · rintro rfl
            have : x = q := funext fun k => hagree i₀ i x hp q hq k (Nat.zero_le _)
            exact this ▸ hq
        rw [h1]
        have h2 : m316_chi (b i) ({p} : Set (Pt316 d)) = 1 := by
          cases b i with
          | true => exact m316_chi_true (Set.singleton_nonempty p)
          | false => rw [m316_chi_false (Set.singleton_nonempty p), vectorSpan_singleton, finrank_bot,
              pow_zero]
        simp [h2]
    · push Not at hne
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hne i, m316_chi_empty, mul_zero]
  | succ m ih =>
    intro C hgood hagree hsum
    by_cases hm : m < d
    · have hzero : ∀ c, ∑ i, e i * m316_chi (b i) (m316_slice (C i) ⟨m, hm⟩ c) = 0 := by
        intro c
        refine ih (fun i => m316_slice (C i) ⟨m, hm⟩ c) (fun i => m316_slice_good (hgood i) _ c) ?_ ?_
        · intro i j x hx y hy k hk
          rcases eq_or_lt_of_le hk with h | h
          · have : k = ⟨m, hm⟩ := Fin.ext h.symm
            rw [this, hx.2, hy.2]
          · exact hagree i j x hx.1 y hy.1 k h
        · intro x
          by_cases hx : x ⟨m, hm⟩ = c
          · refine (Finset.sum_congr rfl fun i _ => ?_).trans (hsum x)
            simp [m316_slice, hx]
          · simp [m316_slice, hx]
      choose X₀ hX₀ using fun i => m316_jumps (hgood i) ⟨m, hm⟩
      obtain ⟨δ, hδ, hgap⟩ := m316_exists_gap (Finset.univ.biUnion X₀)
      have h1 : ∀ i, m316_chi (b i) (C i) = ∑ c ∈ Finset.univ.biUnion X₀,
          (m316_chi (b i) (m316_slice (C i) ⟨m, hm⟩ c) - m316_chi (b i) (m316_slice (C i) ⟨m, hm⟩ (c + δ))) :=
        fun i => (hX₀ i _ (Finset.subset_biUnion_of_mem X₀ (Finset.mem_univ i)) δ hδ hgap).symm
      calc ∑ i, e i * m316_chi (b i) (C i)
          = ∑ c ∈ Finset.univ.biUnion X₀,
            (∑ i, e i * m316_chi (b i) (m316_slice (C i) ⟨m, hm⟩ c) -
              ∑ i, e i * m316_chi (b i) (m316_slice (C i) ⟨m, hm⟩ (c + δ))) := by
            simp only [← Finset.sum_sub_distrib, ← mul_sub]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [h1 i, Finset.mul_sum]
        _ = 0 := by simp [hzero]
    · exact ih C hgood (fun i j x hx y hy k hk => absurd k.isLt (by omega)) hsum

/-- Nonnegative weights on `T` with sum one that represent `x`. -/
def m316_Rep {d : ℕ} (T : Finset (Pt316 d)) (x : Pt316 d) (w : Pt316 d → ℝ) : Prop :=
  (∀ t ∈ T, 0 ≤ w t) ∧ ∑ t ∈ T, w t = 1 ∧ ∑ t ∈ T, w t • t = x

/-- The relative interior of the convex hull: all weights are positive. -/
def m316_ri {d : ℕ} (T : Finset (Pt316 d)) : Set (Pt316 d) :=
  {x | ∃ w : Pt316 d → ℝ, (∀ t ∈ T, 0 < w t) ∧ ∑ t ∈ T, w t = 1 ∧ ∑ t ∈ T, w t • t = x}

theorem m316_mem_hull_iff {d : ℕ} {T : Finset (Pt316 d)} {x : Pt316 d} :
    x ∈ convexHull ℝ (T : Set (Pt316 d)) ↔ ∃ w, m316_Rep T x w := by
  rw [Finset.mem_convexHull']
  rfl

theorem m316_rep_mix {d : ℕ} {T : Finset (Pt316 d)} {x y : Pt316 d} {v w : Pt316 d → ℝ}
    (hv : m316_Rep T x v) (hw : m316_Rep T y w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    m316_Rep T (a • x + b • y) (fun t => a * v t + b * w t) := by
  refine ⟨fun t ht => add_nonneg (mul_nonneg ha (hv.1 t ht)) (mul_nonneg hb (hw.1 t ht)), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv.2.1, hw.2.1, mul_one, mul_one,
      hab]
  · rw [← hv.2.2, ← hw.2.2, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by rw [add_smul, smul_smul, smul_smul]

theorem m316_ri_mix {d : ℕ} {T : Finset (Pt316 d)} {x y : Pt316 d} (hx : x ∈ m316_ri T)
    (hy : y ∈ convexHull ℝ (T : Set (Pt316 d))) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a • x + b • y ∈ m316_ri T := by
  obtain ⟨v, hv, hv1, hvx⟩ := hx
  obtain ⟨w, hw⟩ := m316_mem_hull_iff.1 hy
  have h := m316_rep_mix (v := v) ⟨fun t ht => (hv t ht).le, hv1, hvx⟩ hw ha.le hb hab
  exact ⟨_, fun t ht => add_pos_of_pos_of_nonneg (mul_pos ha (hv t ht))
    (mul_nonneg hb (hw.1 t ht)), h.2⟩

theorem m316_ri_subset {d : ℕ} (T : Finset (Pt316 d)) : m316_ri T ⊆ convexHull ℝ (T : Set (Pt316 d)) := by
  rintro x ⟨w, hw, h⟩
  exact m316_mem_hull_iff.2 ⟨w, fun t ht => (hw t ht).le, h⟩

theorem m316_ri_nonempty {d : ℕ} {T : Finset (Pt316 d)} (h : T.Nonempty) : (m316_ri T).Nonempty := by
  have h1 : (0 : ℝ) < T.card := by exact_mod_cast h.card_pos
  refine ⟨_, fun _ => (T.card : ℝ)⁻¹, fun _ _ => inv_pos.2 h1, ?_, rfl⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h1.ne']

theorem m316_ri_relopen {d : ℕ} (T : Finset (Pt316 d)) : m316_RelOpen (m316_ri T) := by
  rintro x ⟨v, hv, hv1, rfl⟩ y ⟨w, hw, hw1, rfl⟩
  have hne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with h | h
    · simp [h] at hv1
    · exact h
  obtain ⟨t₀, ht₀, hmin⟩ := T.exists_min_image v hne
  have h0 := hv t₀ ht₀
  refine ⟨v t₀, h0, fun t => v t + v t₀ * (v t - w t), fun t ht => ?_, ?_, ?_⟩
  · have h1 : w t ≤ 1 := hw1 ▸ Finset.single_le_sum (fun s hs => (hw s hs).le) ht
    have h2 := hmin t ht
    have h3 := mul_pos h0 (hv t ht)
    nlinarith [mul_le_mul_of_nonneg_left h1 h0.le]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hv1, hw1]
    ring
  · rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    module

theorem m316_hull_bounded {d : ℕ} (T : Finset (Pt316 d)) :
    ∃ R : ℝ, ∀ x ∈ convexHull ℝ (T : Set (Pt316 d)), ∀ i, |x i| ≤ R := by
  have h := isBounded_convexHull.2 (T.finite_toSet.isBounded)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 h
  exact ⟨R, fun x hx i => (norm_le_pi_norm x i).trans (hR x hx)⟩

theorem m316_ri_good {d : ℕ} (T : Finset (Pt316 d)) : m316_Good false (m316_ri T) where
  convex := by
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with h | h
    · have : b = 1 := by linarith
      simpa [← h, this] using hy
    · exact m316_ri_mix hx (m316_ri_subset T hy) h hb hab
  bounded := by
    obtain ⟨R, hR⟩ := m316_hull_bounded T
    exact ⟨R, fun x hx => hR x (m316_ri_subset T hx)⟩
  compact := by simp
  relopen := fun _ => m316_ri_relopen T

theorem m316_hull_good {d : ℕ} (T : Finset (Pt316 d)) :
    m316_Good true (convexHull ℝ (T : Set (Pt316 d))) where
  convex := convex_convexHull ℝ _
  bounded := m316_hull_bounded T
  compact := fun _ => T.finite_toSet.isCompact_convexHull ℝ
  relopen := by simp

theorem m316_span_ri {d : ℕ} (T : Finset (Pt316 d)) :
    vectorSpan ℝ (m316_ri T) = vectorSpan ℝ (T : Set (Pt316 d)) := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨p, hp, q, hq, rfl⟩
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ (m316_ri_subset T hp))
      (convexHull_subset_affineSpan _ (m316_ri_subset T hq))
  · rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨s, hs, t, ht, rfl⟩
    obtain ⟨c, hc⟩ := m316_ri_nonempty ⟨s, hs⟩
    have key : ∀ u ∈ T, (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • u ∈ m316_ri T := fun u hu =>
      m316_ri_mix hc (subset_convexHull ℝ _ hu) (by norm_num) (by norm_num) (by norm_num)
    have h := Submodule.smul_mem _ (2 : ℝ) (vsub_mem_vectorSpan ℝ (key s hs) (key t ht))
    have e : s - t = (2 : ℝ) • (((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • s) -
        ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • t)) := by module
    change s - t ∈ vectorSpan ℝ (m316_ri T)
    rw [e]
    exact h

/-- Every point of the hull is in the relative interior of a face. -/
theorem m316_exists_face {d : ℕ} {S : Finset (Pt316 d)} {x : Pt316 d}
    (hx : x ∈ convexHull ℝ (S : Set (Pt316 d))) : ∃ T, T ⊆ S ∧ supporting316 S T ∧ x ∈ m316_ri T := by
  classical
  obtain ⟨w₀, hw₀⟩ := m316_mem_hull_iff.1 hx
  set T := S.filter fun t => ∃ w, m316_Rep S x w ∧ 0 < w t with hT
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hzero : ∀ w, m316_Rep S x w → ∀ t ∈ S, t ∉ T → w t = 0 := by
    intro w hw t ht htT
    by_contra h
    exact htT (Finset.mem_filter.2 ⟨ht, w, hw, lt_of_le_of_ne (hw.1 t ht) (Ne.symm h)⟩)
  have hne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 : ∑ t ∈ S, w₀ t = 0 := Finset.sum_eq_zero fun t ht => hzero w₀ hw₀ t ht (by simp [h])
    rw [hw₀.2.1] at h1
    exact one_ne_zero h1
  -- one representation that uses all of `T`
  have hall : ∀ U : Finset (Pt316 d), U ⊆ T → ∃ w, m316_Rep S x w ∧ ∀ t ∈ U, 0 < w t := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact fun _ => ⟨w₀, hw₀, by simp⟩
    | insert s U _ ih =>
      intro hU
      obtain ⟨v, hv, hvU⟩ := ih fun t ht => hU (Finset.mem_insert_of_mem ht)
      obtain ⟨-, w, hw, hws⟩ := Finset.mem_filter.1 (hU (Finset.mem_insert_self s U))
      have h3 := m316_rep_mix hv hw (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x by module] at h3
      refine ⟨_, h3, ?_⟩
      intro t ht
      have h1 := hv.1 t (hTS (hU ht))
      have h2 := hw.1 t (hTS (hU ht))
      rcases Finset.mem_insert.1 ht with rfl | ht
      · have := hws; positivity
      · have := hvU t ht; positivity
  obtain ⟨w, hw, hwT⟩ := hall T subset_rfl
  have hxT : x ∈ m316_ri T := by
    refine ⟨w, hwT, ?_, ?_⟩
    · rw [← hw.2.1]
      exact Finset.sum_subset hTS fun t ht htT => hzero w hw t ht htT
    · rw [← hw.2.2]
      refine Finset.sum_subset hTS fun t ht htT => ?_
      rw [hzero w hw t ht htT, zero_smul]
  refine ⟨T, hTS, ⟨hne, ?_⟩, hxT⟩
  set V := vectorSpan ℝ (m316_ri T) with hV
  have hTV : ∀ t ∈ T, t - x ∈ V := by
    intro t ht
    have h1 := m316_ri_mix hxT (subset_convexHull ℝ _ ht) (a := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 := Submodule.smul_mem _ (2 : ℝ) (vsub_mem_vectorSpan ℝ h1 hxT)
    convert h2 using 1
    simp only [vsub_eq_sub]
    module
  let A : Set (Pt316 d) := convexHull ℝ ((S \ T : Finset (Pt316 d)) : Set (Pt316 d))
  let B : Set (Pt316 d) := {z | z - x ∈ V}
  have hA : IsCompact A := (S \ T).finite_toSet.isCompact_convexHull ℝ
  have hBc : Convex ℝ B := by
    intro y hy z hz a b _ _ hab
    have h1 := V.add_mem (V.smul_mem a hy) (V.smul_mem b hz)
    change a • y + b • z - x ∈ V
    convert h1 using 1
    rw [show a = 1 - b by linarith]
    module
  have hBcl : IsClosed B :=
    (Submodule.closed_of_finiteDimensional V).preimage (continuous_id.sub continuous_const)
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro y hyA hyB
    obtain ⟨c, hc0, hc1, hcy⟩ := m316_mem_hull_iff.1 hyA
    obtain ⟨e, he, -, h2⟩ := m316_absorb (m316_ri_good T).convex (m316_ri_relopen T) hxT hyB
    obtain ⟨v, hv0, hv1, hvx⟩ := h2
    -- extend both by zero to `S`
    have hc' : m316_Rep S y (fun t => if t ∈ T then 0 else c t) := by
      refine ⟨fun t ht => ?_, ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · exact le_rfl
        · exact hc0 t (Finset.mem_sdiff.2 ⟨ht, h⟩)
      · rw [← hc1, ← Finset.sum_subset (Finset.sdiff_subset (s := S) (t := T))]
        · exact Finset.sum_congr rfl fun t ht => ite_eq_right (Finset.mem_sdiff.1 ht).2
        · intro t ht h
          have : t ∈ T := by
            by_contra h'
            exact h (Finset.mem_sdiff.2 ⟨ht, h'⟩)
          simp [this]
      · rw [← hcy, ← Finset.sum_subset (Finset.sdiff_subset (s := S) (t := T))]
        · refine Finset.sum_congr rfl fun t ht => ?_
          dsimp only
          rw [ite_eq_right (Finset.mem_sdiff.1 ht).2]
        · intro t ht h
          have : t ∈ T := by
            by_contra h'
            exact h (Finset.mem_sdiff.2 ⟨ht, h'⟩)
          simp [this]
    have hv' : m316_Rep S (x + e • (-(y - x))) (fun t => if t ∈ T then v t else 0) := by
      refine ⟨fun t ht => ?_, ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · exact (hv0 t h).le
        · exact le_rfl
      · rw [← hv1, ← Finset.sum_subset hTS]
        · exact Finset.sum_congr rfl fun t ht => ite_eq_left ht
        · intro t _ h
          simp [h]
      · rw [← hvx, ← Finset.sum_subset hTS]
        · refine Finset.sum_congr rfl fun t ht => ?_
          dsimp only
          rw [ite_eq_left ht]
        · intro t _ h
          simp [h]
    have h1e : 0 < 1 + e := by linarith
    have hmix := m316_rep_mix hv' hc' (a := 1 / (1 + e)) (b := e / (1 + e)) (by positivity)
      (by positivity) (by field_simp)
    have hxx : (1 / (1 + e)) • (x + e • (-(y - x))) + (e / (1 + e)) • y = x := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    rw [hxx] at hmix
    obtain ⟨t, ht, htc⟩ : ∃ t ∈ S \ T, 0 < c t := by
      by_contra h
      push Not at h
      have := Finset.sum_nonpos h
      rw [hc1] at this
      linarith
    have h3 := hzero _ hmix t (Finset.mem_sdiff.1 ht).1 (Finset.mem_sdiff.1 ht).2
    simp only [(Finset.mem_sdiff.1 ht).2, ite_false, mul_zero, zero_add] at h3
    have h4 : 0 < e / (1 + e) * c t := by positivity
    exact h4.ne' h3
  obtain ⟨L, u, v, hLA, huv, hLB⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) hA hBc hBcl hdisj
  have hLV : ∀ z ∈ V, L z = 0 := by
    intro z hz
    by_contra h
    have h1 := hLB (x + ((v - L x) / L z) • z) (by
      change x + ((v - L x) / L z) • z - x ∈ V
      rw [add_sub_cancel_left]
      exact V.smul_mem _ hz)
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at h1
    linarith
  have hLT : ∀ t ∈ T, L t = L x := by
    intro t ht
    have := hLV _ (hTV t ht)
    rw [map_sub] at this
    linarith
  have hLS : ∀ t ∈ S, t ∉ T → L t < L x := by
    intro t ht htT
    have h1 := hLA t (subset_convexHull ℝ _ (by simp [ht, htT]))
    have h2 := hLB x (by change x - x ∈ V; rw [sub_self]; exact V.zero_mem)
    linarith
  refine ⟨L.toLinearMap, L x, fun t ht => ?_, fun t ht => ⟨fun h => hLT t h, fun h => ?_⟩⟩
  · by_cases h : t ∈ T
    · exact (hLT t h).le
    · exact (hLS t ht h).le
  · by_contra h'
    exact (hLS t ht h').ne h

theorem m316_face_subset_of_mem {d : ℕ} {S T U : Finset (Pt316 d)} (hT : supporting316 S T) (hTS : T ⊆ S)
    (hUS : U ⊆ S) {x : Pt316 d} (hxT : x ∈ m316_ri T) (hxU : x ∈ m316_ri U) : U ⊆ T := by
  obtain ⟨-, L, a, hL, hLT⟩ := hT
  obtain ⟨v, -, hv1, hvx⟩ := hxT
  obtain ⟨w, hw, hw1, hwx⟩ := hxU
  have h1 : L x = a := by
    rw [← hvx, map_sum]
    calc ∑ t ∈ T, L (v t • t) = ∑ t ∈ T, v t * a := Finset.sum_congr rfl fun t ht => by
          rw [map_smul, smul_eq_mul, (hLT t (hTS ht)).1 ht]
      _ = a := by rw [← Finset.sum_mul, hv1, one_mul]
  have h2 : ∑ t ∈ U, w t * (a - L t) = 0 := by
    have h3 : ∑ t ∈ U, w t * L t = a := by
      rw [← h1, ← hwx, map_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul]
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, h3, one_mul, sub_self]
  intro t ht
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun t ht =>
    mul_nonneg (hw t ht).le (sub_nonneg.2 (hL t (hUS ht)))).1 h2 t ht
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h (hw t ht).ne'
  · exact (hLT t (hUS ht)).2 (by linarith)

open Classical in
/-- Euler's relation for all nonempty faces, the whole set included. -/
theorem m316_euler {d : ℕ} {S : Finset (Pt316 d)} (hS : S.Nonempty) :
    ∑ T ∈ S.powerset.filter (fun T => supporting316 S T), (-1 : ℤ) ^ dim316 T = 1 := by
  set Φ := S.powerset.filter (fun T => supporting316 S T) with hΦ
  have hmem : ∀ T, T ∈ Φ ↔ T ⊆ S ∧ supporting316 S T := by
    intro T
    simp only [hΦ, Finset.mem_filter, Finset.mem_powerset]
  have h := m316_chi_relation (d := d) (ι := Option Φ) (fun i => i.elim 1 fun _ => -1)
    (fun i => i.elim true fun _ => false) d
    (fun i => i.elim (convexHull ℝ (S : Set (Pt316 d))) fun T => m316_ri T.1)
    (by
      rintro (_ | T)
      · exact m316_hull_good S
      · exact m316_ri_good T.1)
    (fun i j x _ y _ k hk => absurd k.isLt (by omega))
    (by
      intro x
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some]
      by_cases hx : x ∈ convexHull ℝ (S : Set (Pt316 d))
      · obtain ⟨T, hTS, hT, hxT⟩ := m316_exists_face hx
        rw [Finset.sum_eq_single (⟨T, (hmem T).2 ⟨hTS, hT⟩⟩ : Φ)]
        · simp [hx, hxT]
        · rintro ⟨U, hU⟩ - hne
          obtain ⟨hUS, hU⟩ := (hmem U).1 hU
          refine ite_eq_right fun hxU => hne (Subtype.ext ?_)
          exact (m316_face_subset_of_mem hT hTS hUS hxT hxU).antisymm
            (m316_face_subset_of_mem hU hUS hTS hxU hxT)
        · simp
      · refine (congrArg₂ (· + ·) (ite_eq_right hx) (Finset.sum_eq_zero fun T _ =>
          ite_eq_right fun hxT => hx ?_)).trans (add_zero (0 : ℤ))
        exact convexHull_mono (by exact_mod_cast ((hmem T.1).1 T.2).1) (m316_ri_subset _ hxT))
  rw [Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some] at h
  rw [m316_chi_true (by simpa using hS)] at h
  have h1 : ∀ T : Φ, m316_chi false (m316_ri T.1) = (-1) ^ dim316 T.1 := by
    intro T
    rw [m316_chi_false (m316_ri_nonempty ((hmem T.1).1 T.2).2.1), m316_span_ri]
    rfl
  simp only [h1] at h
  rw [← Finset.sum_coe_sort Φ]
  rw [← Finset.mul_sum] at h
  linarith

theorem m316_mem_faces {d : ℕ} {S T : Finset (Pt316 d)} {k : ℕ} :
    T ∈ faces316 S k ↔ T ⊆ S ∧ supporting316 S T ∧ dim316 T = k := by
  classical
  unfold faces316
  simp only [Finset.mem_filter, Finset.mem_powerset]

/-- A face of a face is a face. -/
theorem m316_face_trans {d : ℕ} {S T U : Finset (Pt316 d)} (hUT : U ⊆ T)
    (h1 : supporting316 S T) (h2 : supporting316 T U) : supporting316 S U := by
  classical
  obtain ⟨-, L, a, hL, hLT⟩ := h1
  obtain ⟨hU, M, b, hM, hMU⟩ := h2
  refine ⟨hU, ?_⟩
  -- a common positive step for the finitely many points outside `T`
  have hstep : ∃ e : ℝ, 0 < e ∧ ∀ x ∈ S, x ∉ T → e * (M x - b) < a - L x := by
    have key : ∀ R : Finset (Pt316 d), (∀ x ∈ R, 0 < a - L x) →
        ∃ e : ℝ, 0 < e ∧ ∀ x ∈ R, e * (M x - b) < a - L x := by
      intro R
      induction R using Finset.induction_on with
      | empty => intro _; exact ⟨1, one_pos, by simp⟩
      | insert y R _ ih =>
        intro hR
        obtain ⟨e, he, hR'⟩ := ih fun x hx => hR x (Finset.mem_insert_of_mem hx)
        have hy := hR y (Finset.mem_insert_self _ _)
        refine ⟨min e ((a - L y) / (2 * (|M y - b| + 1))), lt_min he (by positivity), ?_⟩
        intro x hx
        have hm1 := min_le_left e ((a - L y) / (2 * (|M y - b| + 1)))
        have hm2 := min_le_right e ((a - L y) / (2 * (|M y - b| + 1)))
        have hm0 : 0 < min e ((a - L y) / (2 * (|M y - b| + 1))) := lt_min he (by positivity)
        set m := min e ((a - L y) / (2 * (|M y - b| + 1)))
        rcases Finset.mem_insert.1 hx with rfl | hx
        · have h1 : m * (M x - b) ≤ m * (|M x - b| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self (M x - b)]) hm0.le
          have h2 : m * (|M x - b| + 1) ≤ (a - L x) / 2 := by
            have := mul_le_mul_of_nonneg_right hm2 (by positivity : (0 : ℝ) ≤ |M x - b| + 1)
            refine this.trans (le_of_eq ?_)
            field_simp
          linarith
        · have h1 := hR' x hx
          have h3 := hR x (Finset.mem_insert_of_mem hx)
          rcases le_or_gt (M x - b) 0 with h | h
          · nlinarith
          · nlinarith
    obtain ⟨e, he, h⟩ := key (S.filter fun x => x ∉ T) (by
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 := hL x hx.1
      have h2 : L x ≠ a := fun h => hx.2 ((hLT x hx.1).2 h)
      have := lt_of_le_of_ne h1 h2
      linarith)
    exact ⟨e, he, fun x hx hxT => h x (Finset.mem_filter.2 ⟨hx, hxT⟩)⟩
  obtain ⟨e, he, hstep⟩ := hstep
  refine ⟨L + e • M, a + e * b, ?_, ?_⟩
  · intro x hx
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hxT : x ∈ T
    · have := hM x hxT
      have := (hLT x hx).1 hxT
      nlinarith
    · have := hstep x hx hxT
      nlinarith
  · intro x hx
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hxT : x ∈ T
    · rw [hMU x hxT, (hLT x hx).1 hxT]
      constructor
      · intro h; rw [h]
      · intro h
        have : e * (M x - b) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h he.ne'
        · linarith
    · have := hstep x hx hxT
      constructor
      · intro h; exact absurd (hUT h) hxT
      · intro h; nlinarith

theorem m316_dim_mono {d : ℕ} {S T : Finset (Pt316 d)} (h : S ⊆ T) : dim316 S ≤ dim316 T := by
  unfold dim316
  exact Submodule.finrank_mono (vectorSpan_mono ℝ (Finset.coe_subset.2 h))

theorem m316_dim_empty {d : ℕ} : dim316 (∅ : Finset (Pt316 d)) = 0 := by
  unfold dim316
  rw [Finset.coe_empty, vectorSpan_empty, finrank_bot]

theorem m316_span_eq_of_dim_le {d : ℕ} {T S : Finset (Pt316 d)} (hTS : T ⊆ S)
    (hd : dim316 S ≤ dim316 T) :
    vectorSpan ℝ (T : Set (Pt316 d)) = vectorSpan ℝ (S : Set (Pt316 d)) :=
  Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ (Finset.coe_subset.2 hTS)) hd

/-- A functional with one value on a set vanishes on its directions. -/
theorem m316_vanish {d : ℕ} {T : Finset (Pt316 d)} {L : Pt316 d →ₗ[ℝ] ℝ} {a : ℝ}
    (h : ∀ x ∈ T, L x = a) : ∀ v ∈ vectorSpan ℝ (T : Set (Pt316 d)), L v = 0 := by
  have h1 : vectorSpan ℝ (T : Set (Pt316 d)) ≤ LinearMap.ker L := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    change L (x - y) = 0
    rw [map_sub, h x hx, h y hy, sub_self]
  exact fun v hv => h1 hv

/-- The only face of full dimension is the whole set. -/
theorem m316_face_full {d : ℕ} {S T : Finset (Pt316 d)} (hTS : T ⊆ S) (hT : supporting316 S T)
    (hd : dim316 S ≤ dim316 T) : T = S := by
  obtain ⟨⟨t, ht⟩, L, a, -, hLT⟩ := hT
  have h1 := m316_vanish fun x hx => (hLT x (hTS hx)).1 hx
  rw [m316_span_eq_of_dim_le hTS hd] at h1
  refine hTS.antisymm fun s hs => (hLT s hs).2 ?_
  have h2 := h1 _ (vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hs) (Finset.mem_coe.2 (hTS ht)))
  rw [vsub_eq_sub, map_sub, (hLT t (hTS ht)).1 ht] at h2
  linarith

theorem m316_self_face {d : ℕ} {S : Finset (Pt316 d)} (hS : S.Nonempty) : supporting316 S S :=
  ⟨hS, 0, 0, by simp, by simp⟩

theorem m316_f_top {d m : ℕ} {S : Finset (Pt316 d)} (hS : S.Nonempty) (hd : dim316 S = m) :
    f316 S m = 1 := by
  have : faces316 S m = {S} := by
    ext T
    rw [m316_mem_faces, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact m316_face_full h1 h2 (by omega)
    · rintro rfl
      exact ⟨subset_rfl, m316_self_face hS, hd⟩
  rw [f316, this, Finset.card_singleton]

/-- Euler's relation in terms of the face numbers. -/
theorem m316_euler_f {d m : ℕ} {S : Finset (Pt316 d)} (hS : S.Nonempty) (hd : dim316 S = m) :
    ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * f316 S k = 1 := by
  classical
  refine Eq.trans ?_ (m316_euler hS)
  rw [← Finset.sum_fiberwise_of_maps_to (t := range (m + 1)) (g := dim316)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∀ T ∈ (S.powerset.filter fun T => supporting316 S T).filter
        (fun T => dim316 T = k), (-1 : ℤ) ^ dim316 T = (-1) ^ k := fun T hT => by
      rw [(Finset.mem_filter.1 hT).2]
    have h2 : faces316 S k = (S.powerset.filter fun T => supporting316 S T).filter
        (fun T => dim316 T = k) := by
      ext T
      simp only [m316_mem_faces, Finset.mem_filter, Finset.mem_powerset, and_assoc]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_comm, f316, h2]
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    have := m316_dim_mono hT.1
    rw [Finset.mem_range]
    omega

theorem m316_nonempty_of_dim {d m : ℕ} {S : Finset (Pt316 d)} (hd : dim316 S = m + 1) :
    S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  rw [m316_dim_empty] at hd
  omega

theorem m316_euler1 {d : ℕ} {S : Finset (Pt316 d)} (hd : dim316 S = 1) : f316 S 0 = 2 := by
  have hS := m316_nonempty_of_dim hd
  have h := m316_euler_f hS hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m316_f_top hS hd] at h
  push_cast at h
  omega

theorem m316_euler2 {d : ℕ} {S : Finset (Pt316 d)} (hd : dim316 S = 2) : f316 S 0 = f316 S 1 := by
  have hS := m316_nonempty_of_dim hd
  have h := m316_euler_f hS hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m316_f_top hS hd] at h
  push_cast at h
  omega

theorem m316_euler3 {d : ℕ} {S : Finset (Pt316 d)} (hd : dim316 S = 3) :
    f316 S 0 + f316 S 2 = f316 S 1 + 2 := by
  have hS := m316_nonempty_of_dim hd
  have h := m316_euler_f hS hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m316_f_top hS hd] at h
  push_cast at h
  omega

/-- The faces of a face are the faces inside it. -/
theorem m316_faces_below {d k : ℕ} {S T U : Finset (Pt316 d)} (hTS : T ⊆ S) (hT : supporting316 S T) :
    U ∈ faces316 T k ↔ U ∈ faces316 S k ∧ U ⊆ T := by
  rw [m316_mem_faces, m316_mem_faces]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1.trans hTS, m316_face_trans h1 hT h2, h3⟩, h1⟩
  · rintro ⟨⟨h1, ⟨h2, L, a, h4, h5⟩, h3⟩, h6⟩
    exact ⟨h6, ⟨h2, L, a, fun x hx => h4 x (hTS hx), fun x hx => h5 x (hTS hx)⟩, h3⟩

open Classical in
theorem m316_card_below {d k : ℕ} {S T : Finset (Pt316 d)} (hTS : T ⊆ S) (hT : supporting316 S T) :
    ((faces316 S k).filter fun U => U ⊆ T).card = f316 T k := by
  rw [f316]
  congr 1
  ext U
  rw [Finset.mem_filter, m316_faces_below hTS hT]

/-- All functionals that vanish on an edge direction are combinations of two. -/
theorem m316_two_functionals {G : Finset (Pt316 3)} (hG : dim316 G = 1) {L : Pt316 3 →ₗ[ℝ] ℝ}
    (hL0 : L ≠ 0) (hL : ∀ v ∈ vectorSpan ℝ (G : Set (Pt316 3)), L v = 0) :
    ∃ M : Pt316 3 →ₗ[ℝ] ℝ, (∀ v ∈ vectorSpan ℝ (G : Set (Pt316 3)), M v = 0) ∧
      (∀ p q : ℝ, p • L + q • M = 0 → p = 0 ∧ q = 0) ∧
      ∀ N : Pt316 3 →ₗ[ℝ] ℝ, (∀ v ∈ vectorSpan ℝ (G : Set (Pt316 3)), N v = 0) →
        ∃ p q : ℝ, N = p • L + q • M := by
  set V := vectorSpan ℝ (G : Set (Pt316 3)) with hV
  set W : Submodule ℝ (Module.Dual ℝ (Pt316 3)) := V.dualAnnihilator with hW
  have hmem : ∀ N : Pt316 3 →ₗ[ℝ] ℝ, N ∈ W ↔ ∀ v ∈ V, N v = 0 := fun N =>
    Submodule.mem_dualAnnihilator N
  have h1 : Module.finrank ℝ V + Module.finrank ℝ W = 3 :=
    (Subspace.finrank_add_finrank_dualAnnihilator_eq V).trans (Module.finrank_fin_fun ℝ)
  have h2 : Module.finrank ℝ V = 1 := hG
  have h4 : Module.finrank ℝ W = 2 := by omega
  have hLW : L ∈ W := (hmem L).2 hL
  have hne : (⟨L, hLW⟩ : W) ≠ 0 := fun h => hL0 (congrArg Subtype.val h)
  have h5 : 1 < Module.finrank ℝ W := by omega
  obtain ⟨M, hM⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ) (M := W) h5 hne
  refine ⟨M.1, (hmem _).1 M.2, ?_, ?_⟩
  · intro p q h
    exact LinearIndependent.pair_iff.1 hM p q (Subtype.ext h)
  · intro N hN
    have h5 := hM.span_eq_top_of_card_eq_finrank (by simp [h4])
    have h6 : (⟨N, (hmem N).2 hN⟩ : W) ∈ Submodule.span ℝ (Set.range ![⟨L, hLW⟩, M]) := by
      rw [h5]
      trivial
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at h6
    obtain ⟨p, q, h7⟩ := h6
    exact ⟨p, q, (congrArg Subtype.val h7).symm⟩

open Classical in
/-- An edge of a three-dimensional polytope is on exactly two facets. -/
theorem m316_two_facets {S G : Finset (Pt316 3)} (hS : dim316 S = 3) (hG : G ∈ faces316 S 1) :
    ((faces316 S 2).filter fun F => G ⊆ F).card = 2 := by
  obtain ⟨hGS, ⟨⟨g, hg⟩, L, a, hL, hLG⟩, hGd⟩ := m316_mem_faces.1 hG
  have hgS := hGS hg
  have hLg : L g = a := (hLG g hgS).1 hg
  -- a functional with one value on `S` is zero
  have htop : vectorSpan ℝ (S : Set (Pt316 3)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hS)
  have hzero : ∀ N : Pt316 3 →ₗ[ℝ] ℝ, (∀ s ∈ S, N s = N g) → N = 0 := by
    intro N hN
    have h1 := m316_vanish hN
    rw [htop] at h1
    exact LinearMap.ext fun v => h1 v trivial
  have hL0 : L ≠ 0 := by
    rintro rfl
    have h1 : G = S := by
      refine hGS.antisymm fun s hs => (hLG s hs).2 ?_
      rw [← hLg]
      rfl
    rw [h1] at hGd
    omega
  obtain ⟨M, hM, hind, hall⟩ := m316_two_functionals hGd hL0
    (m316_vanish fun x hx => (hLG x (hGS hx)).1 hx)
  have hMG : ∀ x ∈ G, M x = M g := by
    intro x hx
    have h1 := hM _ (vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hg))
    rw [vsub_eq_sub, map_sub] at h1
    linarith
  have hpos : ∀ s ∈ S, s ∉ G → 0 < a - L s := by
    intro s hs hsG
    have h1 := lt_of_le_of_ne (hL s hs) fun h => hsG ((hLG s hs).2 h)
    linarith
  set r : Pt316 3 → ℝ := fun s => (M s - M g) / (a - L s) with hr
  have hrs : ∀ s ∈ S, s ∉ G → M s - M g = r s * (a - L s) := by
    intro s hs hsG
    rw [hr]
    exact (div_mul_cancel₀ _ (hpos s hs hsG).ne').symm
  have hout : (S \ G).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro h
    have := m316_dim_mono h
    omega
  obtain ⟨u, hu, humax⟩ := (S \ G).exists_max_image r hout
  obtain ⟨l, hl, hlmin⟩ := (S \ G).exists_min_image r hout
  rw [Finset.mem_sdiff] at hu hl
  -- the face given by a supporting slope
  set F : ℝ → Finset (Pt316 3) := fun c => S.filter fun s => s ∈ G ∨ r s = c with hF
  have hmemF : ∀ c s, s ∈ F c ↔ s ∈ S ∧ (s ∈ G ∨ r s = c) := by
    intro c s
    simp only [hF, Finset.mem_filter]
  have hFS : ∀ c, F c ⊆ S := fun c s hs => ((hmemF c s).1 hs).1
  have hGF : ∀ c, G ⊆ F c := fun c s hs => (hmemF c s).2 ⟨hGS hs, Or.inl hs⟩
  -- not all slopes agree
  have hFne : ∀ c, F c ≠ S := by
    intro c h
    have h1 : M + c • L = 0 := by
      refine hzero _ fun s hs => ?_
      rw [← h] at hs
      obtain ⟨hs, h2 | h2⟩ := (hmemF c s).1 hs
      · simp only [LinearMap.add_apply, LinearMap.smul_apply, hMG s h2, (hLG s hs).1 h2, hLg]
      · by_cases hsG : s ∈ G
        · simp only [LinearMap.add_apply, LinearMap.smul_apply, hMG s hsG, (hLG s hs).1 hsG, hLg]
        · have h3 := hrs s hs hsG
          rw [h2] at h3
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hLg]
          linarith
    have h2 := hind c 1 (by rw [one_smul, add_comm]; exact h1)
    exact one_ne_zero h2.2
  have hsupp : ∀ c, (∃ s ∈ S, s ∉ G ∧ r s = c) →
      ((∀ s ∈ S, s ∉ G → r s ≤ c) ∨ (∀ s ∈ S, s ∉ G → c ≤ r s)) → F c ∈ faces316 S 2 := by
    intro c ⟨s₀, hs₀, hs₀G, hs₀c⟩ hc
    have hsup : supporting316 S (F c) := by
      refine ⟨⟨g, hGF c hg⟩, ?_⟩
      rcases hc with hc | hc
      · refine ⟨M + c • L, M g + c * a, fun s hs => ?_, fun s hs => ?_⟩
        · by_cases hsG : s ∈ G
          · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hMG s hsG,
              (hLG s hs).1 hsG, le_refl]
          · have h1 := hrs s hs hsG
            have h2 := mul_le_mul_of_nonneg_right (hc s hs hsG) (hpos s hs hsG).le
            simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            linarith
        · rw [hmemF]
          by_cases hsG : s ∈ G
          · simp only [hs, hsG, true_or, and_self, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, hMG s hsG, (hLG s hs).1 hsG]
          · have h1 := hrs s hs hsG
            have h2 := hpos s hs hsG
            simp only [hs, hsG, false_or, true_and, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul]
            constructor
            · intro h; rw [h] at h1; linarith
            · intro h
              have h3 : (r s - c) * (a - L s) = 0 := by linarith
              rcases mul_eq_zero.1 h3 with h3 | h3 <;> linarith
      · refine ⟨-(M + c • L), -(M g + c * a), fun s hs => ?_, fun s hs => ?_⟩
        · by_cases hsG : s ∈ G
          · simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hMG s hsG, (hLG s hs).1 hsG, le_refl]
          · have h1 := hrs s hs hsG
            have h2 := mul_le_mul_of_nonneg_right (hc s hs hsG) (hpos s hs hsG).le
            simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            linarith
        · rw [hmemF]
          by_cases hsG : s ∈ G
          · simp only [hs, hsG, true_or, and_self, LinearMap.neg_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul, hMG s hsG, (hLG s hs).1 hsG]
          · have h1 := hrs s hs hsG
            have h2 := hpos s hs hsG
            simp only [hs, hsG, false_or, true_and, LinearMap.neg_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul]
            constructor
            · intro h; rw [h] at h1; linarith
            · intro h
              have h3 : (r s - c) * (a - L s) = 0 := by linarith
              rcases mul_eq_zero.1 h3 with h3 | h3 <;> linarith
    refine m316_mem_faces.2 ⟨hFS c, hsup, ?_⟩
    have h1 : dim316 (F c) < 3 := by
      by_contra h
      exact hFne c (m316_face_full (hFS c) hsup (by omega))
    have h2 : 1 < dim316 (F c) := by
      by_contra h
      have h3 := m316_span_eq_of_dim_le (hGF c) (by omega)
      have h4 := m316_vanish fun x hx => (hLG x (hGS hx)).1 hx
      rw [h3] at h4
      have h5 := h4 _ (vsub_mem_vectorSpan ℝ
        (Finset.mem_coe.2 ((hmemF c s₀).2 ⟨hs₀, Or.inr hs₀c⟩)) (Finset.mem_coe.2 (hGF c hg)))
      rw [vsub_eq_sub, map_sub, hLg] at h5
      exact hs₀G ((hLG s₀ hs₀).2 (by linarith))
    omega
  have hu' : ∀ s ∈ S, s ∉ G → r s ≤ r u := fun s hs hsG =>
    humax s (Finset.mem_sdiff.2 ⟨hs, hsG⟩)
  have hl' : ∀ s ∈ S, s ∉ G → r l ≤ r s := fun s hs hsG =>
    hlmin s (Finset.mem_sdiff.2 ⟨hs, hsG⟩)
  have hFu := hsupp (r u) ⟨u, hu.1, hu.2, rfl⟩ (Or.inl hu')
  have hFl := hsupp (r l) ⟨l, hl.1, hl.2, rfl⟩ (Or.inr hl')
  have hul : r u ≠ r l := by
    intro h
    refine hFne (r u) ((hFS _).antisymm fun s hs => (hmemF _ s).2 ⟨hs, ?_⟩)
    by_cases hsG : s ∈ G
    · exact Or.inl hsG
    · exact Or.inr (le_antisymm (hu' s hs hsG) (h ▸ hl' s hs hsG))
  have hFul : F (r u) ≠ F (r l) := by
    intro h
    have h1 : u ∈ F (r u) := (hmemF _ u).2 ⟨hu.1, Or.inr rfl⟩
    rw [h] at h1
    rcases ((hmemF _ u).1 h1).2 with h2 | h2
    · exact hu.2 h2
    · exact hul h2
  have hkey : (faces316 S 2).filter (fun F => G ⊆ F) = {F (r u), F (r l)} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hT, hGT⟩
      obtain ⟨hTS, ⟨-, N, b, hN, hNT⟩, hTd⟩ := m316_mem_faces.1 hT
      have hNG : ∀ x ∈ G, N x = b := fun x hx => (hNT x (hGS hx)).1 (hGT hx)
      obtain ⟨p, q, hpq⟩ := hall N (m316_vanish hNG)
      have hNs : ∀ s ∈ S, s ∉ G → N s - b = (q * r s - p) * (a - L s) := by
        intro s hs hsG
        have h1 := hrs s hs hsG
        rw [← hNG g hg, hpq]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hLg]
        linear_combination q * h1
      have hle : ∀ s ∈ S, s ∉ G → q * r s ≤ p := by
        intro s hs hsG
        have h1 := hNs s hs hsG
        have h2 := hN s hs
        have h3 := hpos s hs hsG
        by_contra h
        push Not at h
        have := mul_pos (sub_pos.2 h) h3
        linarith
      have hiff : ∀ s ∈ S, s ∉ G → (s ∈ T ↔ q * r s = p) := by
        intro s hs hsG
        rw [hNT s hs]
        have h1 := hNs s hs hsG
        have h3 := hpos s hs hsG
        constructor
        · intro h
          rw [h, sub_self] at h1
          rcases mul_eq_zero.1 h1.symm with h4 | h4 <;> linarith
        · intro h
          rw [h, sub_self, zero_mul] at h1
          linarith
      -- `T` has a point outside `G`
      obtain ⟨s₀, hs₀T, hs₀G⟩ : ∃ s ∈ T, s ∉ G := by
        by_contra h
        push Not at h
        have := m316_dim_mono (show T ⊆ G from h)
        omega
      have hs₀S := hTS hs₀T
      have hs₀ := (hiff s₀ hs₀S hs₀G).1 hs₀T
      have hTF : q ≠ 0 → T = F (r s₀) := by
        intro hq
        ext s
        rw [hmemF]
        by_cases hsG : s ∈ G
        · simp [hsG, hGT hsG, hGS hsG]
        · constructor
          · intro hs
            refine ⟨hTS hs, Or.inr (mul_left_cancel₀ hq ?_)⟩
            rw [(hiff s (hTS hs) hsG).1 hs, hs₀]
          · rintro ⟨hs, h⟩
            refine (hiff s hs hsG).2 ?_
            rw [h.resolve_left hsG, hs₀]
      rcases lt_trichotomy q 0 with hq | hq | hq
      · right
        rw [hTF hq.ne]
        congr 1
        refine le_antisymm ?_ (hl' s₀ hs₀S hs₀G)
        have h1 := hle l hl.1 hl.2
        by_contra h
        push Not at h
        nlinarith
      · exfalso
        have hp : p = 0 := by rw [← hs₀, hq, zero_mul]
        have h1 : T = S := by
          refine hTS.antisymm fun s hs => ?_
          by_cases hsG : s ∈ G
          · exact hGT hsG
          · exact (hiff s hs hsG).2 (by rw [hq, hp, zero_mul])
        rw [h1] at hTd
        omega
      · left
        rw [hTF hq.ne']
        congr 1
        refine le_antisymm (hu' s₀ hs₀S hs₀G) ?_
        have h1 := hle u hu.1 hu.2
        by_contra h
        push Not at h
        nlinarith
    · rintro (rfl | rfl)
      · exact ⟨hFu, hGF _⟩
      · exact ⟨hFl, hGF _⟩
  rw [hkey, Finset.card_pair hFul]

/-! Faces of neighbouring dimensions -/

theorem m316_face_restrict {d : ℕ} {S T U : Finset (Pt316 d)} (hTS : T ⊆ S) (_hUT : U ⊆ T)
    (hU : supporting316 S U) : supporting316 T U := by
  obtain ⟨h2, L, a, h4, h5⟩ := hU
  exact ⟨h2, L, a, fun x hx => h4 x (hTS hx), fun x hx => h5 x (hTS hx)⟩

theorem m316_dim_lt {d : ℕ} {S T : Finset (Pt316 d)} (hTS : T ⊆ S) (hT : supporting316 S T)
    (hne : T ≠ S) : dim316 T < dim316 S := by
  by_contra h
  exact hne (m316_face_full hTS hT (by omega))

theorem m316_dim_single {d : ℕ} (x : Pt316 d) : dim316 ({x} : Finset (Pt316 d)) = 0 := by
  unfold dim316
  rw [Finset.coe_singleton, vectorSpan_singleton, finrank_bot]

theorem m316_eq_single {d : ℕ} {T : Finset (Pt316 d)} (hd : dim316 T = 0) {v : Pt316 d} (hv : v ∈ T) :
    T = {v} := by
  have h1 : vectorSpan ℝ (T : Set (Pt316 d)) = ⊥ := Submodule.finrank_eq_zero.1 hd
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro hx
    have h2 := vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hv)
    rw [h1, Submodule.mem_bot, vsub_eq_sub] at h2
    exact sub_eq_zero.1 h2
  · rintro rfl
    exact hv

/-- Every nonempty finite set has a vertex. -/
theorem m316_exists_vertex {d : ℕ} : ∀ (n : ℕ) (S : Finset (Pt316 d)), S.card = n → S.Nonempty →
    ∃ v ∈ S, supporting316 S {v} := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hS
    by_cases h : ∀ x ∈ S, ∀ y ∈ S, x = y
    · obtain ⟨v, hv⟩ := hS
      have : S = {v} := by
        ext x
        rw [Finset.mem_singleton]
        exact ⟨fun hx => h x hx v hv, fun hx => hx ▸ hv⟩
      refine ⟨v, hv, ?_⟩
      rw [this]
      exact m316_self_face (Finset.singleton_nonempty v)
    · push Not at h
      obtain ⟨x, hx, y, hy, hxy⟩ := h
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra h
        push Not at h
        exact hxy (funext h)
      obtain ⟨m, hm, hmax⟩ := S.exists_max_image (fun z => z i) hS
      set T := S.filter fun z => z i = m i with hT
      have hTS : T ⊆ S := Finset.filter_subset _ _
      have hmT : m ∈ T := Finset.mem_filter.2 ⟨hm, rfl⟩
      have hTf : supporting316 S T := by
        refine ⟨⟨m, hmT⟩, LinearMap.proj i, m i, fun z hz => hmax z hz, fun z hz => ?_⟩
        simp only [hT, Finset.mem_filter, hz, true_and, LinearMap.proj_apply]
      have hlt : T.card < S.card := by
        refine Finset.card_lt_card ⟨hTS, fun h => hi ?_⟩
        rw [(Finset.mem_filter.1 (h hx)).2, (Finset.mem_filter.1 (h hy)).2]
      obtain ⟨v, hv, hvT⟩ := ih T.card (by omega) T rfl ⟨m, hmT⟩
      exact ⟨v, hTS hv, m316_face_trans (Finset.singleton_subset_iff.2 hv) hTf hvT⟩

theorem m316_exists_small {ι : Type*} (P : Finset ι) (f g : ι → ℝ) (h : ∀ i ∈ P, 0 < f i) :
    ∃ e : ℝ, 0 < e ∧ ∀ i ∈ P, e * g i ≤ f i := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert j P _ ih =>
    obtain ⟨e, he, h1⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hj := h j (Finset.mem_insert_self _ _)
    have hp : 0 < f j / (|g j| + 1) := by positivity
    refine ⟨min e (f j / (|g j| + 1)), lt_min he hp, fun i hi => ?_⟩
    have hm : 0 < min e (f j / (|g j| + 1)) := lt_min he hp
    rcases Finset.mem_insert.1 hi with rfl | hi
    · calc min e (f i / (|g i| + 1)) * g i ≤ min e (f i / (|g i| + 1)) * (|g i| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self (g i)]) hm.le
        _ ≤ f i / (|g i| + 1) * (|g i| + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = f i := by field_simp
    · rcases le_or_gt (g i) 0 with h2 | h2
      · exact (mul_nonpos_of_nonneg_of_nonpos hm.le h2).trans
          (h i (Finset.mem_insert_of_mem hi)).le
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h2.le).trans (h1 i hi)

/-- Two steps below the top there are two different faces above a given face. -/
theorem m316_two_between {d : ℕ} {S G : Finset (Pt316 d)} (hGS : G ⊆ S) (hG : supporting316 S G)
    (hd : dim316 G + 2 ≤ dim316 S) :
    ∃ A B : Finset (Pt316 d), (A ⊆ S ∧ supporting316 S A ∧ G ⊆ A ∧ A ≠ G ∧ A ≠ S) ∧
      (B ⊆ S ∧ supporting316 S B ∧ G ⊆ B ∧ B ≠ G ∧ B ≠ S) ∧ A ≠ B := by
  classical
  obtain ⟨⟨g, hg⟩, L, a, hL, hLG⟩ := hG
  have hgS := hGS hg
  have hLg : L g = a := (hLG g hgS).1 hg
  set V := vectorSpan ℝ (G : Set (Pt316 d)) with hV
  set U := vectorSpan ℝ (S : Set (Pt316 d)) with hU
  -- a direction of `S` on which `L` is zero and that is not a direction of `G`
  obtain ⟨u, huU, huL, huV⟩ : ∃ u ∈ U, L u = 0 ∧ u ∉ V := by
    by_contra h
    push Not at h
    have h1 : Module.finrank ℝ (LinearMap.range (L.domRestrict U)) +
        Module.finrank ℝ (LinearMap.ker (L.domRestrict U)) = Module.finrank ℝ U :=
      LinearMap.finrank_range_add_finrank_ker (L.domRestrict U)
    have h2 : Module.finrank ℝ (LinearMap.range (L.domRestrict U)) ≤ 1 :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_self])
    have h3 : (LinearMap.ker (L.domRestrict U)).map U.subtype ≤ V := by
      rintro _ ⟨⟨x, hxU⟩, hx, rfl⟩
      exact h x hxU hx
    have h4 : Module.finrank ℝ (LinearMap.ker (L.domRestrict U)) ≤ Module.finrank ℝ V := by
      rw [← Submodule.finrank_map_subtype_eq U (LinearMap.ker (L.domRestrict U))]
      exact Submodule.finrank_mono h3
    have h5 : Module.finrank ℝ V + 2 ≤ Module.finrank ℝ U := hd
    omega
  obtain ⟨M, hMu, hMV⟩ := Submodule.exists_le_ker_of_notMem huV
  have hMG : ∀ x ∈ G, M x = M g := by
    intro x hx
    have h1 : M (x - g) = 0 :=
      hMV (vsub_mem_vectorSpan ℝ (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hg))
    rw [map_sub] at h1
    linarith
  have hpos : ∀ s ∈ S, s ∉ G → 0 < a - L s := by
    intro s hs hsG
    have h1 := lt_of_le_of_ne (hL s hs) fun h => hsG ((hLG s hs).2 h)
    linarith
  set r : Pt316 d → ℝ := fun s => (M s - M g) / (a - L s) with hr
  have hrs : ∀ s ∈ S, s ∉ G → M s - M g = r s * (a - L s) := by
    intro s hs hsG
    rw [hr]
    exact (div_mul_cancel₀ _ (hpos s hs hsG).ne').symm
  have hout : (S \ G).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro h
    have := m316_dim_mono h
    omega
  obtain ⟨p, hp, hpmax⟩ := (S \ G).exists_max_image r hout
  obtain ⟨l, hl, hlmin⟩ := (S \ G).exists_min_image r hout
  rw [Finset.mem_sdiff] at hp hl
  set F : ℝ → Finset (Pt316 d) := fun c => S.filter fun s => s ∈ G ∨ r s = c with hF
  have hmemF : ∀ c s, s ∈ F c ↔ s ∈ S ∧ (s ∈ G ∨ r s = c) := by
    intro c s
    simp only [hF, Finset.mem_filter]
  have hFS : ∀ c, F c ⊆ S := fun c s hs => ((hmemF c s).1 hs).1
  have hGF : ∀ c, G ⊆ F c := fun c s hs => (hmemF c s).2 ⟨hGS hs, Or.inl hs⟩
  have hFne : ∀ c, F c ≠ S := by
    intro c h
    have h1 : ∀ s ∈ S, (M + c • L) s = M g + c * a := by
      intro s hs
      rw [← h] at hs
      obtain ⟨hs, h2⟩ := (hmemF c s).1 hs
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      by_cases hsG : s ∈ G
      · rw [hMG s hsG, (hLG s hs).1 hsG]
      · have h3 := hrs s hs hsG
        rw [h2.resolve_left hsG] at h3
        linarith
    have h2 := m316_vanish h1 u huU
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, huL, mul_zero,
      add_zero] at h2
    exact hMu h2
  have hkey : ∀ c, (∃ s ∈ S, s ∉ G ∧ r s = c) →
      ((∀ s ∈ S, s ∉ G → r s ≤ c) ∨ (∀ s ∈ S, s ∉ G → c ≤ r s)) →
      F c ⊆ S ∧ supporting316 S (F c) ∧ G ⊆ F c ∧ F c ≠ G ∧ F c ≠ S := by
    intro c ⟨s₀, hs₀, hs₀G, hs₀c⟩ hc
    refine ⟨hFS c, ⟨⟨g, hGF c hg⟩, ?_⟩, hGF c, fun h => hs₀G ?_, hFne c⟩
    · rcases hc with hc | hc
      · refine ⟨M + c • L, M g + c * a, fun s hs => ?_, fun s hs => ?_⟩
        · by_cases hsG : s ∈ G
          · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hMG s hsG,
              (hLG s hs).1 hsG, le_refl]
          · have h1 := hrs s hs hsG
            have h2 := mul_le_mul_of_nonneg_right (hc s hs hsG) (hpos s hs hsG).le
            simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            linarith
        · rw [hmemF]
          by_cases hsG : s ∈ G
          · simp only [hs, hsG, true_or, and_self, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, hMG s hsG, (hLG s hs).1 hsG]
          · have h1 := hrs s hs hsG
            have h2 := hpos s hs hsG
            simp only [hs, hsG, false_or, true_and, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul]
            constructor
            · intro h; rw [h] at h1; linarith
            · intro h
              have h3 : (r s - c) * (a - L s) = 0 := by linarith
              rcases mul_eq_zero.1 h3 with h3 | h3 <;> linarith
      · refine ⟨-(M + c • L), -(M g + c * a), fun s hs => ?_, fun s hs => ?_⟩
        · by_cases hsG : s ∈ G
          · simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hMG s hsG, (hLG s hs).1 hsG, le_refl]
          · have h1 := hrs s hs hsG
            have h2 := mul_le_mul_of_nonneg_right (hc s hs hsG) (hpos s hs hsG).le
            simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            linarith
        · rw [hmemF]
          by_cases hsG : s ∈ G
          · simp only [hs, hsG, true_or, and_self, LinearMap.neg_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul, hMG s hsG, (hLG s hs).1 hsG]
          · have h1 := hrs s hs hsG
            have h2 := hpos s hs hsG
            simp only [hs, hsG, false_or, true_and, LinearMap.neg_apply, LinearMap.add_apply,
              LinearMap.smul_apply, smul_eq_mul]
            constructor
            · intro h; rw [h] at h1; linarith
            · intro h
              have h3 : (r s - c) * (a - L s) = 0 := by linarith
              rcases mul_eq_zero.1 h3 with h3 | h3 <;> linarith
    · rw [← h]
      exact (hmemF c s₀).2 ⟨hs₀, Or.inr hs₀c⟩
  have hp' : ∀ s ∈ S, s ∉ G → r s ≤ r p := fun s hs hsG =>
    hpmax s (Finset.mem_sdiff.2 ⟨hs, hsG⟩)
  have hl' : ∀ s ∈ S, s ∉ G → r l ≤ r s := fun s hs hsG =>
    hlmin s (Finset.mem_sdiff.2 ⟨hs, hsG⟩)
  refine ⟨F (r p), F (r l), hkey _ ⟨p, hp.1, hp.2, rfl⟩ (Or.inl hp'),
    hkey _ ⟨l, hl.1, hl.2, rfl⟩ (Or.inr hl'), fun h => ?_⟩
  have h1 : p ∈ F (r p) := (hmemF _ p).2 ⟨hp.1, Or.inr rfl⟩
  rw [h] at h1
  have h2 := ((hmemF _ p).1 h1).2.resolve_left hp.2
  refine hFne (r p) ((hFS _).antisymm fun s hs => (hmemF _ s).2 ⟨hs, ?_⟩)
  by_cases hsG : s ∈ G
  · exact Or.inl hsG
  · exact Or.inr (le_antisymm (hp' s hs hsG) (h2 ▸ hl' s hs hsG))

/-- Two different faces of the same dimension meet in a face of smaller dimension. -/
theorem m316_inter_face {d k : ℕ} {S A B : Finset (Pt316 d)} [DecidableEq (Pt316 d)]
    (hA : A ∈ faces316 S k) (hB : B ∈ faces316 S k) (hne : A ≠ B) (hAB : (A ∩ B).Nonempty) :
    A ∩ B ⊆ S ∧ supporting316 S (A ∩ B) ∧ dim316 (A ∩ B) < k := by
  obtain ⟨hAS, ⟨hA1, L, a, hL, hLA⟩, hAd⟩ := m316_mem_faces.1 hA
  obtain ⟨hBS, ⟨hB1, M, b, hM, hMB⟩, hBd⟩ := m316_mem_faces.1 hB
  have hsub : A ∩ B ⊆ S := Finset.inter_subset_left.trans hAS
  have hsup : supporting316 S (A ∩ B) := by
    refine ⟨hAB, L + M, a + b, fun x hx => add_le_add (hL x hx) (hM x hx), fun x hx => ?_⟩
    rw [Finset.mem_inter, hLA x hx, hMB x hx, LinearMap.add_apply]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2]
    · intro h
      have h1 := hL x hx
      have h2 := hM x hx
      constructor <;> linarith
  refine ⟨hsub, hsup, ?_⟩
  by_contra h
  have h1 : A ∩ B = A := m316_face_full Finset.inter_subset_left
    (m316_face_restrict hAS Finset.inter_subset_left hsup) (by omega)
  have h2 : A ⊆ B := fun x hx => (Finset.mem_inter.1 (h1.symm ▸ hx)).2
  exact hne (m316_face_full h2 (m316_face_restrict hBS h2 ⟨hA1, L, a, hL, hLA⟩) (by omega))

/-- A vertex of a polygon is on two edges. -/
theorem m316_polygon_edges {d : ℕ} {S : Finset (Pt316 d)} (hS : dim316 S = 2) {v : Pt316 d} (hv : v ∈ S)
    (hvS : supporting316 S {v}) :
    ∃ A ∈ faces316 S 1, ∃ B ∈ faces316 S 1, v ∈ A ∧ v ∈ B ∧ A ≠ B := by
  obtain ⟨A, B, ⟨hA1, hA2, hA3, hA4, hA5⟩, ⟨hB1, hB2, hB3, hB4, hB5⟩, hAB⟩ :=
    m316_two_between (Finset.singleton_subset_iff.2 hv) hvS (by rw [m316_dim_single]; omega)
  have h1 := m316_dim_lt hA3 (m316_face_restrict hA1 hA3 hvS) hA4.symm
  have h2 := m316_dim_lt hB3 (m316_face_restrict hB1 hB3 hvS) hB4.symm
  have h3 := m316_dim_lt hA1 hA2 hA5
  have h4 := m316_dim_lt hB1 hB2 hB5
  rw [m316_dim_single] at h1 h2
  exact ⟨A, m316_mem_faces.2 ⟨hA1, hA2, by omega⟩, B, m316_mem_faces.2 ⟨hB1, hB2, by omega⟩,
    Finset.singleton_subset_iff.1 hA3, Finset.singleton_subset_iff.1 hB3, hAB⟩

/-- A one-dimensional face has a second vertex. -/
theorem m316_other_vertex {d : ℕ} {S : Finset (Pt316 d)} (hS : dim316 S = 1) (v : Pt316 d) :
    ∃ w ∈ S, supporting316 S {w} ∧ w ≠ v := by
  classical
  have h1 : 1 < (faces316 S 0).card := by
    have := m316_euler1 hS
    unfold f316 at this
    omega
  obtain ⟨W, hW, hWv⟩ := Finset.exists_mem_ne h1 {v}
  obtain ⟨hWS, hWs, hWd⟩ := m316_mem_faces.1 hW
  obtain ⟨w, hw⟩ := hWs.1
  have h2 := m316_eq_single hWd hw
  refine ⟨w, hWS hw, h2 ▸ hWs, fun h => hWv ?_⟩
  rw [h2, h]

/-- A polygon has at least three vertices. -/
theorem m316_polygon_three {d : ℕ} {S : Finset (Pt316 d)} (hS : dim316 S = 2) : 3 ≤ f316 S 0 := by
  classical
  obtain ⟨v, hv, hvS⟩ := m316_exists_vertex _ S rfl (m316_nonempty_of_dim hS)
  obtain ⟨A, hA, B, hB, hvA, hvB, hAB⟩ := m316_polygon_edges hS hv hvS
  obtain ⟨hAS, hAs, hAd⟩ := m316_mem_faces.1 hA
  obtain ⟨hBS, hBs, hBd⟩ := m316_mem_faces.1 hB
  obtain ⟨x, hx, hxA, hxv⟩ := m316_other_vertex hAd v
  obtain ⟨y, hy, hyB, hyv⟩ := m316_other_vertex hBd v
  have hxy : x ≠ y := by
    rintro rfl
    have hvm : v ∈ A ∩ B := Finset.mem_inter.2 ⟨hvA, hvB⟩
    obtain ⟨-, -, h1⟩ := m316_inter_face hA hB hAB ⟨v, hvm⟩
    have h2 := m316_eq_single (by omega) hvm
    have h3 : x ∈ A ∩ B := Finset.mem_inter.2 ⟨hx, hy⟩
    rw [h2, Finset.mem_singleton] at h3
    exact hxv h3
  have hmem : ∀ {z : Pt316 d}, z ∈ S → supporting316 S {z} → {z} ∈ faces316 S 0 := fun hz h =>
    m316_mem_faces.2 ⟨Finset.singleton_subset_iff.2 hz, h, m316_dim_single _⟩
  have h1 := hmem hv hvS
  have h2 := hmem (hAS hx) (m316_face_trans (Finset.singleton_subset_iff.2 hx) hAs hxA)
  have h3 := hmem (hBS hy) (m316_face_trans (Finset.singleton_subset_iff.2 hy) hBs hyB)
  have h4 : ({{v}, {x}, {y}} : Finset (Finset (Pt316 d))) ⊆ faces316 S 0 := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl <;> assumption
  have h5 : ({{v}, {x}, {y}} : Finset (Finset (Pt316 d))).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨_, _, _, by simpa using hxv.symm, by simpa using hyv.symm, by simpa using hxy, rfl⟩
  rw [f316, ← h5]
  exact Finset.card_le_card h4

/-- A proper face is in a facet. -/
theorem m316_in_facet {d : ℕ} {S T : Finset (Pt316 d)} (hS : dim316 S = 3) (hTS : T ⊆ S)
    (hT : supporting316 S T) (hne : T ≠ S) : ∃ F ∈ faces316 S 2, T ⊆ F := by
  have step : ∀ U : Finset (Pt316 d), U ⊆ S → supporting316 S U → dim316 U ≤ 1 →
      ∃ A, A ⊆ S ∧ supporting316 S A ∧ U ⊆ A ∧ dim316 U < dim316 A ∧ dim316 A < 3 := by
    intro U hUS hU hd
    obtain ⟨A, -, ⟨hA1, hA2, hA3, hA4, hA5⟩, -, -⟩ := m316_two_between hUS hU (by omega)
    exact ⟨A, hA1, hA2, hA3, m316_dim_lt hA3 (m316_face_restrict hA1 hA3 hU) hA4.symm,
      hS ▸ m316_dim_lt hA1 hA2 hA5⟩
  have h1 := m316_dim_lt hTS hT hne
  by_cases h2 : dim316 T = 2
  · exact ⟨T, m316_mem_faces.2 ⟨hTS, hT, h2⟩, subset_rfl⟩
  · obtain ⟨A, hA1, hA2, hA3, hA4, hA5⟩ := step T hTS hT (by omega)
    by_cases h3 : dim316 A = 2
    · exact ⟨A, m316_mem_faces.2 ⟨hA1, hA2, h3⟩, hA3⟩
    · obtain ⟨B, hB1, hB2, hB3, hB4, hB5⟩ := step A hA1 hA2 (by omega)
      exact ⟨B, m316_mem_faces.2 ⟨hB1, hB2, by omega⟩, hA3.trans hB3⟩

open Classical in
/-- A vertex of a three-dimensional polytope is on at least three edges. -/
theorem m316_three_edges {S : Finset (Pt316 3)} (hS : dim316 S = 3) {v : Pt316 3} (hv : v ∈ S)
    (hvS : supporting316 S {v}) : 3 ≤ ((faces316 S 1).filter fun G => v ∈ G).card := by
  have hlift : ∀ {F G : Finset (Pt316 3)}, F ∈ faces316 S 2 → G ∈ faces316 F 1 →
      G ∈ faces316 S 1 ∧ G ⊆ F := by
    intro F G hF hG
    obtain ⟨hFS, hFs, -⟩ := m316_mem_faces.1 hF
    exact (m316_faces_below hFS hFs).1 hG
  have hin : ∀ {F : Finset (Pt316 3)}, F ∈ faces316 S 2 → v ∈ F → ∀ G : Finset (Pt316 3),
      ∃ A ∈ faces316 S 1, A ⊆ F ∧ v ∈ A ∧ A ≠ G := by
    intro F hF hvF G
    obtain ⟨hFS, hFs, hFd⟩ := m316_mem_faces.1 hF
    obtain ⟨A, hA, B, hB, hvA, hvB, hAB⟩ := m316_polygon_edges hFd hvF
      (m316_face_restrict hFS (Finset.singleton_subset_iff.2 hvF) hvS)
    by_cases h : A = G
    · exact ⟨B, (hlift hF hB).1, (hlift hF hB).2, hvB, fun h' => hAB (h.trans h'.symm)⟩
    · exact ⟨A, (hlift hF hA).1, (hlift hF hA).2, hvA, h⟩
  obtain ⟨F₀, hF₀, hvF₀⟩ := m316_in_facet hS (Finset.singleton_subset_iff.2 hv) hvS (by
    intro h
    rw [← h, m316_dim_single] at hS
    omega)
  obtain ⟨G, hG, hGF₀, hvG, -⟩ := hin hF₀ (Finset.singleton_subset_iff.1 hvF₀) ∅
  have h2 := m316_two_facets hS hG
  obtain ⟨A, B, hAB, hfil⟩ := Finset.card_eq_two.1 h2
  have hA : A ∈ (faces316 S 2).filter fun F => G ⊆ F := by rw [hfil]; simp
  have hB : B ∈ (faces316 S 2).filter fun F => G ⊆ F := by rw [hfil]; simp
  rw [Finset.mem_filter] at hA hB
  obtain ⟨P, hP, hPA, hvP, hPG⟩ := hin hA.1 (hA.2 hvG) G
  obtain ⟨Q, hQ, hQB, hvQ, hQG⟩ := hin hB.1 (hB.2 hvG) G
  have hPQ : P ≠ Q := by
    rintro rfl
    obtain ⟨h3, h4, h5⟩ := m316_inter_face hA.1 hB.1 hAB ⟨v, Finset.mem_inter.2 ⟨hA.2 hvG, hB.2 hvG⟩⟩
    have h6 : ∀ R ∈ faces316 S 1, R ⊆ A → R ⊆ B → R = A ∩ B := by
      intro R hR hRA hRB
      obtain ⟨hR1, hR2, hR3⟩ := m316_mem_faces.1 hR
      have h7 := Finset.subset_inter hRA hRB
      exact m316_face_full h7 (m316_face_restrict h3 h7 hR2) (by omega)
    exact hPG ((h6 P hP hPA hQB).trans (h6 G hG hA.2 hB.2).symm)
  have h3 : ({G, P, Q} : Finset (Finset (Pt316 3))) ⊆ (faces316 S 1).filter fun G => v ∈ G := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rw [Finset.mem_filter]
    rcases hT with rfl | rfl | rfl
    · exact ⟨hG, hvG⟩
    · exact ⟨hP, hvP⟩
    · exact ⟨hQ, hvQ⟩
  have h4 : ({G, P, Q} : Finset (Finset (Pt316 3))).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, hPG.symm, hQG.symm, hPQ, rfl⟩
  exact h4.symm.le.trans (Finset.card_le_card h3)

/-- The number of pairs of an edge and a facet. -/
theorem m316_edge_facet_count {S : Finset (Pt316 3)} (hS : dim316 S = 3) :
    ∑ F ∈ faces316 S 2, f316 F 0 = 2 * f316 S 1 := by
  classical
  have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := faces316 S 2) (t := faces316 S 1) (fun F G : Finset (Pt316 3) => G ⊆ F)
  have h2 : ∀ F ∈ faces316 S 2, (Finset.bipartiteAbove (fun F G : Finset (Pt316 3) => G ⊆ F)
      (faces316 S 1) F).card = f316 F 0 := by
    intro F hF
    obtain ⟨hFS, hFs, hFd⟩ := m316_mem_faces.1 hF
    rw [m316_euler2 hFd, ← m316_card_below hFS hFs]
    exact congrArg Finset.card (by ext G; simp [Finset.bipartiteAbove])
  have h3 : ∀ G ∈ faces316 S 1, (Finset.bipartiteBelow (fun F G : Finset (Pt316 3) => G ⊆ F)
      (faces316 S 2) G).card = 2 := by
    intro G hG
    exact (congrArg Finset.card (by ext F; simp [Finset.bipartiteBelow])).trans (m316_two_facets hS hG)
  rw [Finset.sum_congr rfl h2, Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul] at h1
  rw [h1, f316, mul_comm]

theorem m316_necessary {S : Finset (Pt316 3)} (hS : dim316 S = 3) :
    f316 S 0 + f316 S 2 = f316 S 1 + 2 ∧ f316 S 2 + 4 ≤ 2 * f316 S 0 ∧
      f316 S 0 + 4 ≤ 2 * f316 S 2 := by
  classical
  have h0 := m316_euler3 hS
  have h1 : f316 S 2 * 3 ≤ 2 * f316 S 1 := by
    rw [← m316_edge_facet_count hS, f316, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun F hF => m316_polygon_three (m316_mem_faces.1 hF).2.2
  have h2 : f316 S 0 * 3 ≤ f316 S 1 * 2 := by
    refine Finset.card_mul_le_card_mul (s := faces316 S 0) (t := faces316 S 1)
      (fun V G : Finset (Pt316 3) => V ⊆ G) ?_ ?_
    · intro V hV
      obtain ⟨hVS, hVs, hVd⟩ := m316_mem_faces.1 hV
      obtain ⟨v, hv⟩ := hVs.1
      have h3 := m316_eq_single hVd hv
      subst h3
      exact (m316_three_edges hS (hVS hv) hVs).trans
        (le_of_eq (congrArg Finset.card (by ext G; simp [Finset.bipartiteAbove])))
    · intro G hG
      obtain ⟨hGS, hGs, hGd⟩ := m316_mem_faces.1 hG
      rw [← m316_euler1 hGd, ← m316_card_below hGS hGs]
      exact le_of_eq (congrArg Finset.card (by ext V; simp [Finset.bipartiteBelow]))
  omega

/-! A family with many facets -/

theorem m316_dim_three {S : Finset (Pt316 3)}
    (h : ∀ (L : Pt316 3 →ₗ[ℝ] ℝ) (a : ℝ), (∀ x ∈ S, L x = a) → L = 0) : dim316 S = 3 := by
  have htop : vectorSpan ℝ (S : Set (Pt316 3)) = ⊤ := by
    by_contra hne
    obtain ⟨L, hL0, hL⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    apply hL0
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact h L 0 (by simp)
    · refine h L (L x) fun y hy => ?_
      have h1 : y -ᵥ x ∈ vectorSpan ℝ (S : Set (Pt316 3)) :=
        vsub_mem_vectorSpan ℝ (by exact_mod_cast hy) (by exact_mod_cast hx)
      have h2 : L (y - x) = 0 := hL h1
      rw [map_sub] at h2
      linarith
  unfold dim316
  rw [htop, finrank_top]
  simp

theorem m316_card_vertices {d : ℕ} {S : Finset (Pt316 d)} (h : ∀ x ∈ S, supporting316 S {x}) :
    f316 S 0 = S.card := by
  classical
  have : faces316 S 0 = S.image fun x => {x} := by
    ext T
    rw [m316_mem_faces, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨v, hv⟩ := h2.1
      exact ⟨v, h1 hv, (m316_eq_single h3 hv).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa using hx, h x hx, m316_dim_single x⟩
  unfold f316
  rw [this, Finset.card_image_of_injective _ Finset.singleton_injective]

theorem m316_vertices_le {d : ℕ} (S : Finset (Pt316 d)) : f316 S 0 ≤ S.card := by
  classical
  have : faces316 S 0 ⊆ S.image fun x => {x} := by
    intro T hT
    rw [m316_mem_faces] at hT
    obtain ⟨v, hv⟩ := hT.2.1.1
    exact Finset.mem_image.2 ⟨v, hT.1 hv, (m316_eq_single hT.2.2 hv).symm⟩
  exact (Finset.card_le_card this).trans Finset.card_image_le

/-- A sequence with very fast growth. -/
def m316_growth (i : ℕ) : ℕ := 4 ^ i * (i.factorial) ^ 2

theorem m316_growth_pos (i : ℕ) : 0 < m316_growth i := by unfold m316_growth; positivity

theorem m316_growth_succ (i : ℕ) : m316_growth (i + 1) = 4 * (i + 1) ^ 2 * m316_growth i := by
  unfold m316_growth
  rw [Nat.factorial_succ]
  ring

theorem m316_growth_mono : Monotone m316_growth := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [m316_growth_succ]
  nlinarith [m316_growth_pos i, Nat.zero_le (i ^ 2), Nat.zero_le i, Nat.zero_le (i ^ 2 * m316_growth i),
    Nat.zero_le (i * m316_growth i)]

theorem m316_growth_lt {m l : ℕ} (h : m < l) : 4 * l ^ 2 * m316_growth m ≤ m316_growth l := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  rw [m316_growth_succ]
  exact Nat.mul_le_mul_left _ (m316_growth_mono (by omega))

noncomputable def m316_height (q i : ℕ) : ℝ := if i < q then 0 else (m316_growth i : ℝ)

theorem m316_height_nonneg (q i : ℕ) : 0 ≤ m316_height q i := by
  unfold m316_height; split_ifs <;> positivity

theorem m316_height_le (q i : ℕ) : m316_height q i ≤ m316_growth i := by
  unfold m316_height; split_ifs
  · positivity
  · exact le_rfl

noncomputable def m316_point (q i : ℕ) : Pt316 3 := ![(i : ℝ), (i : ℝ) ^ 2, m316_height q i]

theorem m316_point_inj (q : ℕ) : Function.Injective (m316_point q) := by
  intro i j h
  have := congrFun h 0
  simpa [m316_point] using this

theorem m316_apply_pt (L : Pt316 3 →ₗ[ℝ] ℝ) : ∃ α β γ : ℝ, (∀ q i, L (m316_point q i) =
    α * i + β * (i : ℝ) ^ 2 + γ * m316_height q i) ∧ (α = 0 → β = 0 → γ = 0 → L = 0) := by
  have hL : ∀ x : Pt316 3, L x = x 0 * L (Pi.single 0 1) + x 1 * L (Pi.single 1 1) +
      x 2 * L (Pi.single 2 1) := by
    intro x
    have : x = x 0 • (Pi.single 0 1 : Pt316 3) + x 1 • (Pi.single 1 1 : Pt316 3) +
        x 2 • (Pi.single 2 1 : Pt316 3) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [this]
    simp
  refine ⟨L (Pi.single 0 1), L (Pi.single 1 1), L (Pi.single 2 1), fun q i => ?_,
    fun h1 h2 h3 => ?_⟩
  · rw [hL]
    simp [m316_point]
    ring
  · refine LinearMap.ext fun x => ?_
    rw [hL x, h1, h2, h3]
    simp

/-- A quadratic function with three roots vanishes. -/
theorem m316_three_roots {α β a : ℝ} {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hi : α * i + β * (i : ℝ) ^ 2 = a) (hj : α * j + β * (j : ℝ) ^ 2 = a)
    (hk : α * k + β * (k : ℝ) ^ 2 = a) : α = 0 ∧ β = 0 ∧ a = 0 := by
  have h1 : (i : ℝ) < j := by exact_mod_cast hij
  have h2 : (j : ℝ) < k := by exact_mod_cast hjk
  have e1 : ((j : ℝ) - i) * (α + β * (i + j)) = 0 := by linear_combination hj - hi
  have e2 : ((k : ℝ) - j) * (α + β * (j + k)) = 0 := by linear_combination hk - hj
  have e1' := (mul_eq_zero.1 e1).resolve_left (by linarith)
  have e2' := (mul_eq_zero.1 e2).resolve_left (by linarith)
  have e3 : ((k : ℝ) - i) * β = 0 := by linear_combination e2' - e1'
  have hb := (mul_eq_zero.1 e3).resolve_left (by linarith)
  have ha : α = 0 := by rw [hb] at e1'; linarith
  refine ⟨ha, hb, ?_⟩
  rw [← hi, ha, hb]; ring

/-- The heights outgrow every quadratic function. -/
theorem m316_no_four {q i j k l : ℕ} (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : q ≤ l)
    {α β γ a : ℝ} (hi : α * i + β * (i : ℝ) ^ 2 + γ * m316_height q i = a)
    (hj : α * j + β * (j : ℝ) ^ 2 + γ * m316_height q j = a)
    (hk : α * k + β * (k : ℝ) ^ 2 + γ * m316_height q k = a)
    (hl' : α * l + β * (l : ℝ) ^ 2 + γ * m316_height q l = a) : γ = 0 := by
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have h2 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  have h3 : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
  have h0 : (0 : ℝ) ≤ i := by positivity
  have hm : γ * (m316_height q l * ((j - i) * (k - i) * (k - j)) - m316_height q i * ((l - j) * (l - k) * (k - j))
      + m316_height q j * ((l - i) * (l - k) * (k - i)) - m316_height q k * ((l - i) * (l - j) * (j - i))) = 0 := by
    linear_combination ((j - i) * (k - i) * (k - j) : ℝ) * hl' - ((l - j) * (l - k) * (k - j) : ℝ) * hi
      + ((l - i) * (l - k) * (k - i) : ℝ) * hj - ((l - i) * (l - j) * (j - i) : ℝ) * hk
  refine (mul_eq_zero.1 hm).resolve_right ?_
  have hlval : m316_height q l = m316_growth l := by unfold m316_height; rw [ite_eq_right (by omega)]
  have gl : (0 : ℝ) < m316_growth l := by exact_mod_cast m316_growth_pos l
  have gi : 4 * (l : ℝ) ^ 2 * m316_height q i ≤ m316_growth l := by
    have := m316_growth_lt (show i < l by omega)
    have h' : 4 * (l : ℝ) ^ 2 * m316_growth i ≤ m316_growth l := by exact_mod_cast this
    exact (mul_le_mul_of_nonneg_left (m316_height_le q i) (by positivity)).trans h'
  have gk : 4 * (l : ℝ) ^ 2 * m316_height q k ≤ m316_growth l := by
    have := m316_growth_lt hkl
    have h' : 4 * (l : ℝ) ^ 2 * m316_growth k ≤ m316_growth l := by exact_mod_cast this
    exact (mul_le_mul_of_nonneg_left (m316_height_le q k) (by positivity)).trans h'
  set D : ℝ := (j - i) * (k - i) * (k - j) with hD
  have d1 : (1 : ℝ) ≤ j - i := by linarith
  have d2 : (1 : ℝ) ≤ k - i := by linarith
  have d3 : (1 : ℝ) ≤ k - j := by linarith
  have hD1 : (k : ℝ) - j ≤ D := by
    have h := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le d1 d2)
      (show (0 : ℝ) ≤ k - j by linarith)
    rw [one_mul] at h
    exact h
  have hD2 : (j : ℝ) - i ≤ D := by
    have h := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le d2 d3)
      (show (0 : ℝ) ≤ j - i by linarith)
    rw [mul_one, ← mul_assoc] at h
    exact h
  have hDp : 0 < D := by linarith
  have b1 : ((l : ℝ) - j) * (l - k) * (k - j) ≤ (l : ℝ) ^ 2 * D := by
    have e : ((l : ℝ) - j) * (l - k) ≤ (l : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have e0 : 0 ≤ ((l : ℝ) - j) * (l - k) := mul_nonneg (by linarith) (by linarith)
    exact mul_le_mul e hD1 (by linarith) (by positivity)
  have b2 : ((l : ℝ) - i) * (l - j) * (j - i) ≤ (l : ℝ) ^ 2 * D := by
    have e : ((l : ℝ) - i) * (l - j) ≤ (l : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    exact mul_le_mul e hD2 (by linarith) (by positivity)
  have c1 : 4 * (m316_height q i * (((l : ℝ) - j) * (l - k) * (k - j))) ≤ m316_growth l * D := by
    calc 4 * (m316_height q i * (((l : ℝ) - j) * (l - k) * (k - j)))
        ≤ 4 * (m316_height q i * ((l : ℝ) ^ 2 * D)) := by
          have := mul_le_mul_of_nonneg_left b1 (m316_height_nonneg q i); linarith
      _ = (4 * (l : ℝ) ^ 2 * m316_height q i) * D := by ring
      _ ≤ m316_growth l * D := mul_le_mul_of_nonneg_right gi hDp.le
  have c2 : 4 * (m316_height q k * (((l : ℝ) - i) * (l - j) * (j - i))) ≤ m316_growth l * D := by
    calc 4 * (m316_height q k * (((l : ℝ) - i) * (l - j) * (j - i)))
        ≤ 4 * (m316_height q k * ((l : ℝ) ^ 2 * D)) := by
          have := mul_le_mul_of_nonneg_left b2 (m316_height_nonneg q k); linarith
      _ = (4 * (l : ℝ) ^ 2 * m316_height q k) * D := by ring
      _ ≤ m316_growth l * D := mul_le_mul_of_nonneg_right gk hDp.le
  have c3 : 0 ≤ m316_height q j * (((l : ℝ) - i) * (l - k) * (k - i)) :=
    mul_nonneg (m316_height_nonneg q j) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  have c4 : 0 < m316_growth l * D := mul_pos gl hDp
  rw [hlval]
  intro h
  linarith

open Classical in
noncomputable def m316_family (q n : ℕ) : Finset (Pt316 3) := (range n).image (m316_point q)

theorem m316_family_vertex {q n i : ℕ} (hi : i < n) : supporting316 (m316_family q n) {m316_point q i} := by
  classical
  refine ⟨by simp, (2 * i : ℝ) • LinearMap.proj 0 - LinearMap.proj 1, (i : ℝ) ^ 2, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    simp [m316_point]
    nlinarith [sq_nonneg ((i : ℝ) - j)]
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_singleton, (m316_point_inj q).eq_iff]
    simp only [m316_point, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro rfl; ring
    · intro h
      have : ((i : ℝ) - j) ^ 2 = 0 := by linarith
      have h' : (i : ℝ) = j := by
        have := pow_eq_zero_iff (two_ne_zero) |>.1 this
        linarith
      exact_mod_cast h'.symm

theorem m316_family_card (q n : ℕ) : (m316_family q n).card = n := by
  classical
  unfold m316_family
  rw [Finset.card_image_of_injective _ (m316_point_inj q), Finset.card_range]

theorem m316_family_f0 (q n : ℕ) : f316 (m316_family q n) 0 = n := by
  classical
  rw [m316_card_vertices, m316_family_card]
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
  exact m316_family_vertex (Finset.mem_range.1 hj)

theorem m316_family_dim {q n : ℕ} (hq : 3 ≤ q) (hqn : q < n) : dim316 (m316_family q n) = 3 := by
  classical
  refine m316_dim_three fun L a h => ?_
  obtain ⟨α, β, γ, h1, h2⟩ := m316_apply_pt L
  have key : ∀ i < n, α * i + β * (i : ℝ) ^ 2 + γ * m316_height q i = a := fun i hi => by
    rw [← h1]; exact h _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
  have hz : ∀ i < q, α * i + β * (i : ℝ) ^ 2 = a := fun i hi => by
    have := key i (by omega)
    unfold m316_height at this
    rw [ite_eq_left hi] at this
    linarith
  obtain ⟨ha, hb, hc⟩ := m316_three_roots (show 0 < 1 by omega) (show 1 < 2 by omega)
    (hz 0 (by omega)) (hz 1 (by omega)) (hz 2 (by omega))
  refine h2 ha hb ?_
  have h3 := key q hqn
  have gp : (0 : ℝ) < m316_growth q := by exact_mod_cast m316_growth_pos q
  unfold m316_height at h3
  rw [ite_eq_right (lt_irrefl q), ha, hb, hc] at h3
  have : γ * m316_growth q = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_right gp.ne'

theorem m316_four_of_card {T : Finset ℕ} (h : 4 ≤ T.card) :
    ∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, ∃ l ∈ T, i < j ∧ j < k ∧ k < l := by
  obtain ⟨U, hU, hc⟩ := Finset.exists_subset_card_eq h
  let e := U.orderEmbOfFin hc
  refine ⟨e 0, hU (U.orderEmbOfFin_mem hc 0), e 1, hU (U.orderEmbOfFin_mem hc 1),
    e 2, hU (U.orderEmbOfFin_mem hc 2), e 3, hU (U.orderEmbOfFin_mem hc 3), ?_, ?_, ?_⟩ <;>
  · exact e.strictMono (by decide)

/-- A proper face with at least four points is the base. -/
theorem m316_family_face {q n : ℕ} (_hq : 3 ≤ q) {T : Finset (Pt316 3)}
    (hT : T ⊆ m316_family q n) (hs : supporting316 (m316_family q n) T) (hne : T ≠ m316_family q n) (hc : 4 ≤ T.card) :
    T = (m316_family q n).filter fun x => x 2 = 0 := by
  classical
  obtain ⟨-, L, a, -, hL⟩ := hs
  obtain ⟨α, β, γ, h1, h2⟩ := m316_apply_pt L
  have hnt : ¬ (α = 0 ∧ β = 0 ∧ γ = 0) := by
    rintro ⟨x1, x2, x3⟩
    apply hne
    obtain ⟨t, htT⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    have h0 := h2 x1 x2 x3
    have e1 := (hL t (hT htT)).1 htT
    refine Finset.Subset.antisymm hT fun x hx => (hL x hx).2 ?_
    rw [← e1, h0]; simp
  set U := (range n).filter fun i => m316_point q i ∈ T with hU
  have hUT : U.image (m316_point q) = T := by
    ext x
    simp only [hU, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi.2
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hT hx)
      exact ⟨i, ⟨hi, hx⟩, rfl⟩
  have hUc : 4 ≤ U.card := by
    rw [← hUT, Finset.card_image_of_injective _ (m316_point_inj q)] at hc; exact hc
  have key : ∀ i ∈ U, α * i + β * (i : ℝ) ^ 2 + γ * m316_height q i = a := fun i hi => by
    have hi' := (Finset.mem_filter.1 hi).2
    rw [← h1]; exact (hL _ (hT hi')).1 hi'
  obtain ⟨i, hi, j, hj, k, hk, l, hl, hij, hjk, hkl⟩ := m316_four_of_card hUc
  have low : ∀ i, i < q → m316_height q i = 0 := fun i hi => by unfold m316_height; rw [ite_eq_left hi]
  rcases lt_or_ge l q with hlq | hlq
  · have e1 := key i hi
    have e2 := key j hj
    have e3 := key k hk
    rw [low i (by omega)] at e1
    rw [low j (by omega)] at e2
    rw [low k (by omega)] at e3
    obtain ⟨x1, x2, x3⟩ := m316_three_roots (α := α) (β := β) (a := a) hij hjk
      (by linarith) (by linarith) (by linarith)
    have hg : γ ≠ 0 := fun h => hnt ⟨x1, x2, h⟩
    ext x
    rw [Finset.mem_filter]
    constructor
    · intro hx
      refine ⟨hT hx, ?_⟩
      have := (hL x (hT hx)).1 hx
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 (hT hx)
      rw [h1, x1, x2, x3] at this
      have : γ * m316_height q m = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hg
      simpa [m316_point] using this
    · rintro ⟨hx, hx2⟩
      refine (hL x hx).2 ?_
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
      have hm : m316_height q m = 0 := by simpa [m316_point] using hx2
      rw [h1, x1, x2, x3, hm]
      ring
  · exfalso
    have hg := m316_no_four hij hjk hkl hlq (key i hi) (key j hj) (key k hk) (key l hl)
    have e1 := key i hi
    have e2 := key j hj
    have e3 := key k hk
    rw [hg] at e1 e2 e3
    obtain ⟨x1, x2, -⟩ := m316_three_roots (α := α) (β := β) (a := a) hij hjk
      (by linarith) (by linarith) (by linarith)
    exact hnt ⟨x1, x2, hg⟩

theorem m316_base_card {q n : ℕ} (hqn : q < n) : ((m316_family q n).filter fun x => x 2 = 0).card = q := by
  classical
  have : ((m316_family q n).filter fun x => x 2 = 0) = (range q).image (m316_point q) := by
    ext x
    simp only [m316_family, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, h⟩
      refine ⟨i, ?_, rfl⟩
      by_contra hc
      have hh : m316_height q i = 0 := by simpa [m316_point] using h
      unfold m316_height at hh
      rw [ite_eq_right hc] at hh
      have := m316_growth_pos i
      have h' : m316_growth i = 0 := by exact_mod_cast hh
      omega
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, by omega, rfl⟩, ?_⟩
      simp [m316_point, m316_height, hi]
  rw [this, Finset.card_image_of_injective _ (m316_point_inj q), Finset.card_range]

theorem m316_base_facet {q n : ℕ} (hq : 3 ≤ q) (hqn : q < n) :
    ((m316_family q n).filter fun x => x 2 = 0) ∈ faces316 (m316_family q n) 2 ∧
      f316 ((m316_family q n).filter fun x => x 2 = 0) 0 = q := by
  classical
  set B := (m316_family q n).filter fun x => x 2 = 0 with hB
  have hcard : B.card = q := m316_base_card hqn
  have hsub : B ⊆ m316_family q n := Finset.filter_subset _ _
  have hBs : supporting316 (m316_family q n) B := by
    refine ⟨Finset.card_pos.1 (by omega), -LinearMap.proj 2, 0, ?_, ?_⟩
    · intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      have := m316_height_nonneg q j
      simpa [m316_point] using this
    · intro x hx
      rw [hB, Finset.mem_filter]
      simp [hx]
  have hv : f316 B 0 = q := by
    rw [m316_card_vertices, hcard]
    intro x hx
    have hx' := hsub hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx'
    exact m316_face_restrict hsub (by simpa using hx) (m316_family_vertex (Finset.mem_range.1 hj))
  have hne : B ≠ m316_family q n := fun h => by
    have := m316_family_card q n
    rw [← h, hcard] at this
    omega
  have hlt := m316_dim_lt hsub hBs hne
  rw [m316_family_dim hq hqn] at hlt
  refine ⟨m316_mem_faces.2 ⟨hsub, hBs, ?_⟩, hv⟩
  have h0 : dim316 B ≠ 0 := fun h => by
    obtain ⟨x, hx⟩ := hBs.1
    have := m316_eq_single h hx
    rw [this] at hcard
    simp at hcard
    omega
  have h1 : dim316 B ≠ 1 := fun h => by
    have := m316_euler1 h
    omega
  omega

/-- The face numbers of the family. -/
theorem m316_family_numbers {q n : ℕ} (hq : 3 ≤ q) (hqn : q < n) :
    f316 (m316_family q n) 2 + q + 1 = 2 * n := by
  classical
  have hd := m316_family_dim hq hqn
  obtain ⟨hB, hBq⟩ := m316_base_facet hq hqn
  set B := (m316_family q n).filter fun x => x 2 = 0 with hBdef
  have hsum := m316_edge_facet_count hd
  have hother : ∀ F ∈ (faces316 (m316_family q n) 2).erase B, f316 F 0 = 3 := by
    intro F hF
    obtain ⟨hne, hF'⟩ := Finset.mem_erase.1 hF
    obtain ⟨h1, h2, h3⟩ := m316_mem_faces.1 hF'
    have hlow := m316_polygon_three h3
    have hup := m316_vertices_le F
    have hFS : F ≠ m316_family q n := fun h => by rw [h, hd] at h3; omega
    have : ¬ 4 ≤ F.card := fun h => hne (m316_family_face hq h1 h2 hFS h)
    omega
  rw [← Finset.add_sum_erase _ _ hB, Finset.sum_congr rfl hother, hBq, Finset.sum_const,
    Finset.card_erase_of_mem hB, smul_eq_mul] at hsum
  have heul := m316_euler3 hd
  rw [m316_family_f0] at heul
  have hpos : 0 < (faces316 (m316_family q n) 2).card := Finset.card_pos.2 ⟨_, hB⟩
  have hf : f316 (m316_family q n) 2 = (faces316 (m316_family q n) 2).card := rfl
  omega

/-! Polar duality in dimension three -/

/-- The functional given by the dot product with `u`. -/
noncomputable def m316_dotWith (u : Pt316 3) : Pt316 3 →ₗ[ℝ] ℝ :=
  u 0 • LinearMap.proj 0 + u 1 • LinearMap.proj 1 + u 2 • LinearMap.proj 2

theorem m316_dotWith_apply (u x : Pt316 3) : m316_dotWith u x = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 := by
  simp [m316_dotWith]

theorem m316_dotWith_comm (u x : Pt316 3) : m316_dotWith u x = m316_dotWith x u := by
  simp only [m316_dotWith_apply]; ring

theorem m316_exists_dt (L : Pt316 3 →ₗ[ℝ] ℝ) : ∃ u, L = m316_dotWith u := by
  refine ⟨![L (Pi.single 0 1), L (Pi.single 1 1), L (Pi.single 2 1)], LinearMap.ext fun x => ?_⟩
  have : x = x 0 • (Pi.single 0 1 : Pt316 3) + x 1 • (Pi.single 1 1 : Pt316 3) +
      x 2 • (Pi.single 2 1 : Pt316 3) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [this]
  rw [m316_dotWith_apply]
  simp
  ring

theorem m316_ri_eq {d : ℕ} {T : Finset (Pt316 d)} {x : Pt316 d} {L : Pt316 d →ₗ[ℝ] ℝ} {b : ℝ}
    (hx : x ∈ m316_ri T) (h : ∀ t ∈ T, L t ≤ b) (hxb : L x = b) : ∀ t ∈ T, L t = b := by
  obtain ⟨w, hw, hw1, rfl⟩ := hx
  have h0 : ∑ t ∈ T, w t * (b - L t) = 0 := by
    rw [map_sum] at hxb
    simp only [map_smul, smul_eq_mul] at hxb
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, hxb]
    ring
  intro t ht
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun t ht =>
    mul_nonneg (hw t ht).le (sub_nonneg.2 (h t ht))).1 h0 t ht
  have h2 := (mul_eq_zero.1 h1).resolve_left (hw t ht).ne'
  linarith

theorem m316_hull_le {d : ℕ} {T : Finset (Pt316 d)} {x : Pt316 d} {L : Pt316 d →ₗ[ℝ] ℝ} {b : ℝ}
    (hx : x ∈ convexHull ℝ (T : Set (Pt316 d))) (h : ∀ t ∈ T, L t ≤ b) : L x ≤ b := by
  obtain ⟨w, hw, hw1, rfl⟩ := m316_mem_hull_iff.1 hx
  rw [map_sum]
  calc ∑ t ∈ T, L (w t • t) ≤ ∑ t ∈ T, w t * b := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [map_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (h t ht) (hw t ht)
    _ = b := by rw [← Finset.sum_mul, hw1, one_mul]

theorem m316_hull_eq {d : ℕ} {T : Finset (Pt316 d)} {x : Pt316 d} {L : Pt316 d →ₗ[ℝ] ℝ} {b : ℝ}
    (hx : x ∈ convexHull ℝ (T : Set (Pt316 d))) (h : ∀ t ∈ T, L t = b) : L x = b := by
  refine le_antisymm (m316_hull_le hx fun t ht => (h t ht).le) ?_
  have := m316_hull_le (L := -L) (b := -b) hx fun t ht => by simp [h t ht]
  simpa using this

/-- A center and one normalized functional for each facet. -/
structure m316_Polar (S : Finset (Pt316 3)) (c : Pt316 3) (a : Finset (Pt316 3) → Pt316 3) : Prop where
  dim : dim316 S = 3
  center : c ∈ m316_ri S
  le : ∀ F ∈ faces316 S 2, ∀ x ∈ S, m316_dotWith (a F) (x - c) ≤ 1
  eq : ∀ F ∈ faces316 S 2, ∀ x ∈ S, (x ∈ F ↔ m316_dotWith (a F) (x - c) = 1)

theorem m316_exists_polar {S : Finset (Pt316 3)} (hS : dim316 S = 3) : ∃ c a, m316_Polar S c a := by
  classical
  obtain ⟨c, hc⟩ := m316_ri_nonempty (m316_nonempty_of_dim hS)
  have key : ∀ F : Finset (Pt316 3), ∃ u : Pt316 3, F ∈ faces316 S 2 →
      ∀ x ∈ S, m316_dotWith u (x - c) ≤ 1 ∧ (x ∈ F ↔ m316_dotWith u (x - c) = 1) := by
    intro F
    by_cases hF : F ∈ faces316 S 2
    · obtain ⟨h1, ⟨-, L, b, hL, hLF⟩, h3⟩ := m316_mem_faces.1 hF
      have hlt : L c < b := by
        refine lt_of_le_of_ne (m316_hull_le (m316_ri_subset S hc) hL) fun h => ?_
        have h4 := m316_ri_eq hc hL h
        have : F = S := Finset.Subset.antisymm h1 fun x hx => (hLF x hx).2 (h4 x hx)
        rw [this, hS] at h3
        omega
      have hp : 0 < b - L c := by linarith
      obtain ⟨u, hu⟩ := m316_exists_dt ((b - L c)⁻¹ • L)
      refine ⟨u, fun _ x hx => ?_⟩
      have hval : m316_dotWith u (x - c) = (L x - L c) / (b - L c) := by
        rw [← hu, LinearMap.smul_apply, map_sub, smul_eq_mul]
        field_simp
      rw [hval]
      refine ⟨(div_le_one hp).2 (by linarith [hL x hx]), ?_⟩
      rw [hLF x hx, div_eq_one_iff_eq hp.ne']
      constructor <;> intro h <;> linarith
    · exact ⟨0, fun h => absurd h hF⟩
  choose a ha using key
  exact ⟨c, a, hS, hc, fun F hF x hx => (ha F hF x hx).1, fun F hF x hx => (ha F hF x hx).2⟩

/-- The polytope is cut out by its facets. -/
theorem m316_polar_hull {S : Finset (Pt316 3)} {c : Pt316 3} {a : Finset (Pt316 3) → Pt316 3}
    (P : m316_Polar S c a) {z : Pt316 3} (hz : ∀ F ∈ faces316 S 2, m316_dotWith (a F) z ≤ 1) :
    c + z ∈ convexHull ℝ (S : Set (Pt316 3)) := by
  set K := convexHull ℝ (S : Set (Pt316 3)) with hK
  have hKc : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  let g : ℝ → Pt316 3 := fun t => c + t • z
  have hg : Continuous g := by fun_prop
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ∩ g ⁻¹' K) :=
    isCompact_Icc.inter_right (hKc.isClosed.preimage hg)
  obtain ⟨t, ⟨⟨ht0, ht1⟩, htK⟩, hmax⟩ := hcomp.exists_isGreatest
    ⟨0, ⟨le_rfl, zero_le_one⟩, by
      change c + (0 : ℝ) • z ∈ K
      rw [zero_smul, add_zero]; exact m316_ri_subset S P.center⟩
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · have : c + (1 : ℝ) • z ∈ K := htK
    rwa [one_smul] at this
  exfalso
  have htK' : c + t • z ∈ K := htK
  obtain ⟨T, hTS, hTs, hT⟩ := m316_exists_face htK'
  by_cases hne : T = S
  · subst hne
    have htop : z ∈ vectorSpan ℝ (m316_ri T) := by
      rw [m316_span_ri]
      have h3 : Module.finrank ℝ (vectorSpan ℝ (T : Set (Pt316 3))) = 3 := P.dim
      have h4 : vectorSpan ℝ (T : Set (Pt316 3)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [h3]; simp)
      rw [h4]; trivial
    obtain ⟨e, he, h1, -⟩ := m316_absorb (m316_ri_good T).convex (m316_ri_relopen T) hT htop
    have hs : 0 < min e (1 - t) := lt_min he (by linarith)
    have h2 := m316_shrink (m316_ri_good T).convex hT h1 hs.le (min_le_left _ _)
    have h3 : t + min e (1 - t) ≤ t := hmax ⟨⟨by linarith, by linarith [min_le_right e (1 - t)]⟩, by
      change c + (t + min e (1 - t)) • z ∈ K
      rw [add_smul, ← add_assoc]
      exact m316_ri_subset T h2⟩
    linarith
  · obtain ⟨F, hF, hTF⟩ := m316_in_facet P.dim hTS hTs hne
    have h1 : m316_dotWith (a F) (c + t • z) = 1 + m316_dotWith (a F) c := by
      refine m316_hull_eq (m316_ri_subset T hT) fun x hx => ?_
      have := (P.eq F hF x (hTS hx)).1 (hTF hx)
      rw [map_sub] at this
      linarith
    rw [map_add, map_smul, smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (hz F hF) ht0
    linarith

theorem m316_polar_zero {S : Finset (Pt316 3)} {c : Pt316 3} {a : Finset (Pt316 3) → Pt316 3}
    (P : m316_Polar S c a) {u : Pt316 3} (hu : ∀ F ∈ faces316 S 2, m316_dotWith (a F) u ≤ 0) :
    u = 0 := by
  obtain ⟨R, hR⟩ := m316_hull_bounded S
  ext i
  by_contra hne
  have hne' : u i ≠ 0 := hne
  have hp : 0 < |u i| := abs_pos.2 hne'
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR c (m316_ri_subset S P.center) i)
  set s := (R + |c i| + 1) / |u i| with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 := hR _ (m316_polar_hull P (z := s • u) fun F hF => by
    rw [map_smul, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (hu F hF) hs0
    linarith) i
  have h2 : |s * u i| = R + |c i| + 1 := by
    rw [abs_mul, abs_of_nonneg hs0, hs]; field_simp
  have h3 : |s * u i| ≤ |c i + s * u i| + |c i| := by
    have := abs_sub (c i + s * u i) (c i)
    rwa [add_sub_cancel_left] at this
  have h4 : |c i + s * u i| ≤ R := by simpa using h1
  linarith

open Classical in
/-- The points of the polar polytope. -/
noncomputable def m316_polarSet (S : Finset (Pt316 3)) (a : Finset (Pt316 3) → Pt316 3) :
    Finset (Pt316 3) := (faces316 S 2).image a

open Classical in
/-- The face of the polar polytope that belongs to a point `v`. -/
noncomputable def m316_vertexFacet (S : Finset (Pt316 3)) (a : Finset (Pt316 3) → Pt316 3) (c v : Pt316 3) :
    Finset (Pt316 3) := (m316_polarSet S a).filter fun y => m316_dotWith y (v - c) = 1

theorem m316_mem_pol {S : Finset (Pt316 3)} {a : Finset (Pt316 3) → Pt316 3}
    {y : Pt316 3} : y ∈ m316_polarSet S a ↔ ∃ F ∈ faces316 S 2, a F = y := by
  classical
  unfold m316_polarSet; exact Finset.mem_image

theorem m316_mem_dfa {S : Finset (Pt316 3)} {c : Pt316 3} {a : Finset (Pt316 3) → Pt316 3}
    (P : m316_Polar S c a) {v : Pt316 3} (hv : v ∈ S) {F : Finset (Pt316 3)}
    (hF : F ∈ faces316 S 2) : a F ∈ m316_vertexFacet S a c v ↔ v ∈ F := by
  classical
  unfold m316_vertexFacet
  rw [Finset.mem_filter, P.eq F hF v hv]
  exact ⟨fun h => h.2, fun h => ⟨m316_mem_pol.2 ⟨F, hF, rfl⟩, h⟩⟩

theorem m316_polar_inj {S : Finset (Pt316 3)} {c : Pt316 3} {a : Finset (Pt316 3) → Pt316 3}
    (P : m316_Polar S c a) {F G : Finset (Pt316 3)} (hF : F ∈ faces316 S 2)
    (hG : G ∈ faces316 S 2) (h : a F = a G) : F = G := by
  ext x
  constructor <;> intro hx
  · have hxS := (m316_mem_faces.1 hF).1 hx
    rw [P.eq G hG x hxS, ← h, ← P.eq F hF x hxS]; exact hx
  · have hxS := (m316_mem_faces.1 hG).1 hx
    rw [P.eq F hF x hxS, h, ← P.eq G hG x hxS]; exact hx

theorem m316_polar_dim {S : Finset (Pt316 3)} {c : Pt316 3} {a : Finset (Pt316 3) → Pt316 3}
    (P : m316_Polar S c a) : dim316 (m316_polarSet S a) = 3 := by
  refine m316_dim_three fun L k h => ?_
  obtain ⟨u, rfl⟩ := m316_exists_dt L
  have h1 : ∀ F ∈ faces316 S 2, m316_dotWith (a F) u = k := fun F hF => by
    rw [m316_dotWith_comm]; exact h _ (m316_mem_pol.2 ⟨F, hF, rfl⟩)
  have h0 : u = 0 := by
    rcases le_total k 0 with hk | hk
    · exact m316_polar_zero P fun F hF => by rw [h1 F hF]; exact hk
    · have := m316_polar_zero P (u := -u) fun F hF => by rw [map_neg, h1 F hF]; linarith
      exact neg_eq_zero.1 this
  refine LinearMap.ext fun x => ?_
  rw [h0, m316_dotWith_apply]; simp

theorem m316_polar_vertex {S : Finset (Pt316 3)} {c : Pt316 3} {a : Finset (Pt316 3) → Pt316 3}
    (P : m316_Polar S c a) : ∀ y ∈ m316_polarSet S a, supporting316 (m316_polarSet S a) {y} := by
  intro y hy
  obtain ⟨F, hF, rfl⟩ := m316_mem_pol.1 hy
  obtain ⟨hFS, hFs, hFd⟩ := m316_mem_faces.1 hF
  obtain ⟨x, hx⟩ := m316_ri_nonempty hFs.1
  have hxF := m316_ri_subset F hx
  have hFle : ∀ G ∈ faces316 S 2, ∀ t ∈ F, m316_dotWith (a G) t ≤ 1 + m316_dotWith (a G) c := fun G hG t ht => by
    have := P.le G hG t (hFS ht)
    rw [map_sub] at this
    linarith
  refine ⟨by simp, m316_dotWith (x - c), 1, ?_, ?_⟩
  · intro y hy
    obtain ⟨G, hG, rfl⟩ := m316_mem_pol.1 hy
    rw [m316_dotWith_comm, map_sub]
    linarith [m316_hull_le hxF (hFle G hG)]
  · intro y hy
    obtain ⟨G, hG, rfl⟩ := m316_mem_pol.1 hy
    rw [m316_dotWith_comm, map_sub, Finset.mem_singleton]
    constructor
    · intro h
      rw [m316_polar_inj P hG hF h]
      have := m316_hull_eq hxF (L := m316_dotWith (a F)) (b := 1 + m316_dotWith (a F) c) fun t ht => by
        have := (P.eq F hF t (hFS ht)).1 ht
        rw [map_sub] at this
        linarith
      linarith
    · intro h
      have h1 := m316_ri_eq hx (hFle G hG) (by linarith)
      obtain ⟨hGS, hGs, hGd⟩ := m316_mem_faces.1 hG
      have hFG : F ⊆ G := fun t ht => by
        rw [P.eq G hG t (hFS ht), map_sub, h1 t ht]; ring
      rw [m316_face_full hFG (m316_face_restrict hGS hFG hFs) (by omega)]

theorem m316_in_some_facet {S : Finset (Pt316 3)} {c : Pt316 3} {a : Finset (Pt316 3) → Pt316 3}
    (P : m316_Polar S c a) {v : Pt316 3} (hv : v ∈ S) (hvS : supporting316 S {v}) :
    ∃ F ∈ faces316 S 2, v ∈ F := by
  obtain ⟨F, hF, h⟩ := m316_in_facet P.dim (Finset.singleton_subset_iff.2 hv) hvS fun h => by
    have h1 := m316_dim_single v
    rw [h, P.dim] at h1
    omega
  exact ⟨F, hF, Finset.singleton_subset_iff.1 h⟩

theorem m316_vertexFacet_face {S : Finset (Pt316 3)} {c : Pt316 3} {a : Finset (Pt316 3) → Pt316 3}
    (P : m316_Polar S c a) {v : Pt316 3} (hv : v ∈ S) (hvS : supporting316 S {v}) :
    supporting316 (m316_polarSet S a) (m316_vertexFacet S a c v) := by
  classical
  obtain ⟨F, hF, hvF⟩ := m316_in_some_facet P hv hvS
  refine ⟨⟨a F, (m316_mem_dfa P hv hF).2 hvF⟩, m316_dotWith (v - c), 1, ?_, ?_⟩
  · intro y hy
    obtain ⟨G, hG, rfl⟩ := m316_mem_pol.1 hy
    rw [m316_dotWith_comm]; exact P.le G hG v hv
  · intro y hy
    unfold m316_vertexFacet
    rw [Finset.mem_filter, m316_dotWith_comm]
    exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩

/-- A vertex is determined by the facets that contain it. -/
theorem m316_polar_sep {S : Finset (Pt316 3)} {c : Pt316 3} {a : Finset (Pt316 3) → Pt316 3}
    (P : m316_Polar S c a) {v w : Pt316 3} (hv : v ∈ S) (hvS : supporting316 S {v})
    (hw : w ∈ S) (h : ∀ F ∈ faces316 S 2, v ∈ F → w ∈ F) : w = v := by
  classical
  obtain ⟨e, he, hs⟩ := m316_exists_small ((faces316 S 2).filter fun F => v ∉ F)
    (fun F => 1 - m316_dotWith (a F) (v - c)) (fun F => m316_dotWith (a F) (v - w)) fun F hF => by
      obtain ⟨hF, hvF⟩ := Finset.mem_filter.1 hF
      have h1 := P.le F hF v hv
      have h2 : m316_dotWith (a F) (v - c) ≠ 1 := fun h => hvF ((P.eq F hF v hv).2 h)
      have := lt_of_le_of_ne h1 h2
      linarith
  have hmem := m316_polar_hull P (z := (v - c) + e • (v - w)) fun F hF => by
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hvF : v ∈ F
    · have h1 := (P.eq F hF v hv).1 hvF
      have h2 := (P.eq F hF w hw).1 (h F hF hvF)
      have h3 : m316_dotWith (a F) (v - w) = 0 := by
        rw [show v - w = (v - c) - (w - c) by abel, map_sub, h1, h2, sub_self]
      rw [h1, h3]; linarith
    · have := hs F (Finset.mem_filter.2 ⟨hF, hvF⟩)
      linarith
  obtain ⟨-, L, b, hL, hLv⟩ := hvS
  have h1 := m316_hull_le hmem hL
  have h2 := (hLv v hv).1 (Finset.mem_singleton_self v)
  rw [show c + ((v - c) + e • (v - w)) = v + e • (v - w) by abel, map_add, map_smul, map_sub,
    smul_eq_mul, h2] at h1
  have h3 := hL w hw
  have h4 : L w = b := by
    refine le_antisymm h3 ?_
    by_contra hc
    have : 0 < e * (b - L w) := mul_pos he (by linarith)
    linarith
  exact Finset.mem_singleton.1 ((hLv w hw).2 h4)

/-- Every proper face of the polar polytope is inside the face of a vertex. -/
theorem m316_polar_key {S : Finset (Pt316 3)} {c : Pt316 3} {a : Finset (Pt316 3) → Pt316 3}
    (P : m316_Polar S c a) {G : Finset (Pt316 3)} (hG : G ⊆ m316_polarSet S a)
    (hGs : supporting316 (m316_polarSet S a) G) (hne : G ≠ m316_polarSet S a) :
    ∃ v ∈ S, supporting316 S {v} ∧ G ⊆ m316_vertexFacet S a c v := by
  classical
  obtain ⟨⟨y, hy⟩, L, b, hL, hLG⟩ := hGs
  obtain ⟨u, rfl⟩ := m316_exists_dt L
  have hL' : ∀ F ∈ faces316 S 2, m316_dotWith (a F) u ≤ b := fun F hF => by
    rw [m316_dotWith_comm]; exact hL _ (m316_mem_pol.2 ⟨F, hF, rfl⟩)
  have hb : 0 < b := by
    by_contra hb
    have h0 := m316_polar_zero P fun F hF => (hL' F hF).trans (not_lt.1 hb)
    have hz : ∀ x, m316_dotWith u x = 0 := fun x => by rw [h0, m316_dotWith_apply]; simp
    have h1 := (hLG y (hG hy)).1 hy
    rw [hz] at h1
    exact hne (Finset.Subset.antisymm hG fun x hx => (hLG x hx).2 (by rw [hz, h1]))
  have hval : ∀ F, m316_dotWith (a F) (b⁻¹ • u) = m316_dotWith (a F) u / b := fun F => by
    rw [map_smul, smul_eq_mul]; field_simp
  have hmem := m316_polar_hull P (z := b⁻¹ • u) fun F hF => by
    rw [hval]; exact (div_le_one hb).2 (hL' F hF)
  obtain ⟨T, hTS, hTs, hT⟩ := m316_exists_face hmem
  obtain ⟨w, hwT, hwt⟩ := m316_exists_vertex _ T rfl hTs.1
  have hwS := m316_face_trans (Finset.singleton_subset_iff.2 hwT) hTs hwt
  refine ⟨w, hTS hwT, hwS, fun y hy => ?_⟩
  obtain ⟨F, hF, rfl⟩ := m316_mem_pol.1 (hG hy)
  rw [m316_mem_dfa P (hTS hwT) hF, P.eq F hF w (hTS hwT), map_sub]
  have h1 := (hLG _ (hG hy)).1 hy
  rw [m316_dotWith_comm] at h1
  have h2 : m316_dotWith (a F) (c + b⁻¹ • u) = 1 + m316_dotWith (a F) c := by
    rw [map_add, hval, h1, div_self hb.ne']; ring
  have h3 := m316_ri_eq hT (fun t ht => by
    have := P.le F hF t (hTS ht)
    rw [map_sub] at this
    linarith) h2 w hwT
  linarith

theorem m316_vertexFacet_facet {S : Finset (Pt316 3)} {c : Pt316 3} {a : Finset (Pt316 3) → Pt316 3}
    (P : m316_Polar S c a) {v : Pt316 3} (hv : v ∈ S) (hvS : supporting316 S {v}) :
    m316_vertexFacet S a c v ∈ faces316 (m316_polarSet S a) 2 := by
  classical
  have hsub : m316_vertexFacet S a c v ⊆ m316_polarSet S a := by unfold m316_vertexFacet; exact Finset.filter_subset _ _
  have hne : m316_vertexFacet S a c v ≠ m316_polarSet S a := by
    intro h
    have h1 : ∀ F ∈ faces316 S 2, m316_dotWith (a F) (v - c) = 1 := fun F hF => by
      have : a F ∈ m316_vertexFacet S a c v := by rw [h]; exact m316_mem_pol.2 ⟨F, hF, rfl⟩
      exact (P.eq F hF v hv).1 ((m316_mem_dfa P hv hF).1 this)
    have h2 := m316_polar_zero P (u := -(v - c)) fun F hF => by
      rw [map_neg, h1 F hF]; norm_num
    obtain ⟨F, hF, -⟩ := m316_in_some_facet P hv hvS
    have h3 := h1 F hF
    rw [neg_eq_zero.1 h2, map_zero] at h3
    exact zero_ne_one h3
  obtain ⟨G, hG, hvG⟩ := m316_in_facet (m316_polar_dim P) hsub (m316_vertexFacet_face P hv hvS) hne
  obtain ⟨hG1, hG2, hG3⟩ := m316_mem_faces.1 hG
  obtain ⟨w, hw, hwS, hGw⟩ := m316_polar_key P hG1 hG2 fun h => by
    have := m316_polar_dim P
    rw [← h] at this
    omega
  have hwv : w = v := m316_polar_sep P hv hvS hw fun F hF hvF =>
    (m316_mem_dfa P hw hF).1 (hGw (hvG ((m316_mem_dfa P hv hF).2 hvF)))
  subst hwv
  rwa [Finset.Subset.antisymm hvG hGw]

theorem m316_polar_f2 {S : Finset (Pt316 3)} {c : Pt316 3} {a : Finset (Pt316 3) → Pt316 3}
    (P : m316_Polar S c a) : f316 (m316_polarSet S a) 2 = f316 S 0 := by
  classical
  set V := S.filter fun v => supporting316 S {v} with hV
  have h1 : faces316 S 0 = V.image fun x => {x} := by
    ext T
    rw [m316_mem_faces, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨v, hv⟩ := h2.1
      have h4 := m316_eq_single h3 hv
      exact ⟨v, Finset.mem_filter.2 ⟨h1 hv, h4 ▸ h2⟩, h4.symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx, hxs⟩ := Finset.mem_filter.1 hx
      exact ⟨by simpa using hx, hxs, m316_dim_single x⟩
  have h2 : faces316 (m316_polarSet S a) 2 = V.image fun v => m316_vertexFacet S a c v := by
    ext G
    rw [Finset.mem_image]
    constructor
    · intro hG
      obtain ⟨hG1, hG2, hG3⟩ := m316_mem_faces.1 hG
      obtain ⟨w, hw, hwS, hGw⟩ := m316_polar_key P hG1 hG2 fun h => by
        have := m316_polar_dim P
        rw [← h] at this
        omega
      obtain ⟨hD1, hD2, hD3⟩ := m316_mem_faces.1 (m316_vertexFacet_facet P hw hwS)
      exact ⟨w, Finset.mem_filter.2 ⟨hw, hwS⟩,
        (m316_face_full hGw (m316_face_restrict hD1 hGw hG2) (by omega)).symm⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hv, hvs⟩ := Finset.mem_filter.1 hv
      exact m316_vertexFacet_facet P hv hvs
  unfold f316
  rw [h1, h2, Finset.card_image_of_injective _ Finset.singleton_injective]
  refine Finset.card_image_of_injOn fun v hv w hw h => ?_
  obtain ⟨hv, hvs⟩ := Finset.mem_filter.1 hv
  obtain ⟨hw, hws⟩ := Finset.mem_filter.1 hw
  refine (m316_polar_sep P hv hvs hw fun F hF hvF => ?_).symm
  have h' : m316_vertexFacet S a c v = m316_vertexFacet S a c w := h
  rw [← m316_mem_dfa P hw hF, ← h', m316_mem_dfa P hv hF]
  exact hvF

theorem m316_polar_f0 {S : Finset (Pt316 3)} {c : Pt316 3} {a : Finset (Pt316 3) → Pt316 3}
    (P : m316_Polar S c a) : f316 (m316_polarSet S a) 0 = f316 S 2 := by
  classical
  rw [m316_card_vertices (m316_polar_vertex P)]
  unfold m316_polarSet f316
  exact Finset.card_image_of_injOn fun F hF G hG h => m316_polar_inj P hF hG h
/-- Every three-dimensional polytope has a dual with exchanged face numbers. -/
theorem m316_dual {S : Finset (Pt316 3)} (hS : dim316 S = 3) : ∃ T : Finset (Pt316 3),
    dim316 T = 3 ∧ f316 T 0 = f316 S 2 ∧ f316 T 2 = f316 S 0 := by
  obtain ⟨c, a, P⟩ := m316_exists_polar hS
  exact ⟨m316_polarSet S a, m316_polar_dim P, m316_polar_f0 P, m316_polar_f2 P⟩

theorem m316_many_facets {v f : ℕ} (h1 : f + 4 ≤ 2 * v) (h2 : v ≤ f) : ∃ S : Finset (Pt316 3),
    dim316 S = 3 ∧ f316 S 0 = v ∧ f316 S 2 = f := by
  obtain ⟨q, hq⟩ : ∃ q, f + q + 1 = 2 * v := ⟨2 * v - f - 1, by omega⟩
  have h3 := m316_family_numbers (q := q) (n := v) (by omega) (by omega)
  exact ⟨m316_family q v, m316_family_dim (by omega) (by omega), m316_family_f0 q v, by omega⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro v e f
  constructor
  · rintro ⟨S, hS, rfl, rfl, rfl⟩
    exact m316_necessary hS
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨S, hS, h4, h5⟩ : ∃ S : Finset (Pt316 3), dim316 S = 3 ∧ f316 S 0 = v ∧
        f316 S 2 = f := by
      rcases le_total v f with h | h
      · exact m316_many_facets h2 h
      · obtain ⟨S, hS, h4, h5⟩ := m316_many_facets h3 h
        obtain ⟨T, hT, h6, h7⟩ := m316_dual hS
        exact ⟨T, hT, by rw [h6, h5], by rw [h7, h4]⟩
    have h6 := m316_euler3 hS
    exact ⟨S, hS, h4, by omega, h5⟩
