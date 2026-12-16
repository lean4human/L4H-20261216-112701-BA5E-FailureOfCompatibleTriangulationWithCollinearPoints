import Target
import Mathlib.Tactic

/-!
Two sets of seven points whose points all lie on the boundary of the hull. In the second set six points
lie on one line, so every triangle of a triangulation uses the seventh point. In the first set the
points lie on two sides of a right triangle, four on each side. Every point is then the first of three
neighbors on one side. The triangle that uses the third of them and the first one contains the one
between them on an edge, which is not allowed in a triangulation.
-/

/-- A point of a hull on a supporting line lies in the hull of the points on this line. -/
theorem line_face (φ : CTPoint →ₗ[ℝ] ℝ) {A : Set CTPoint} (hA : ∀ a ∈ A, 0 ≤ φ a) {x : CTPoint}
    (hx : x ∈ convexHull ℝ A) (h0 : φ x = 0) : x ∈ convexHull ℝ (A ∩ {a | φ a = 0}) := by
  have hsub : convexHull ℝ A ⊆
      {y | 0 ≤ φ y ∧ (φ y = 0 → y ∈ convexHull ℝ (A ∩ {a | φ a = 0}))} := by
    apply convexHull_min
    · intro a ha
      exact ⟨hA a ha, fun h => subset_convexHull ℝ _ ⟨ha, h⟩⟩
    · intro y hy z hz a b ha hb hab
      obtain ⟨hy0, hy1⟩ := hy
      obtain ⟨hz0, hz1⟩ := hz
      have e : φ (a • y + b • z) = a * φ y + b * φ z := by simp
      have p1 := mul_nonneg ha hy0
      have p2 := mul_nonneg hb hz0
      refine ⟨by rw [e]; linarith, fun h => ?_⟩
      rw [e] at h
      have h1 : a * φ y = 0 := by linarith
      have h2 : b * φ z = 0 := by linarith
      rcases mul_eq_zero.mp h1 with ha0 | h1
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1, zero_smul, one_smul, zero_add]
        rw [hb1, one_mul] at h2
        exact hz1 h2
      · rcases mul_eq_zero.mp h2 with hb0 | h2
        · have ha1 : a = 1 := by linarith
          rw [hb0, ha1, zero_smul, one_smul, add_zero]
          exact hy1 h1
        · exact (convex_convexHull ℝ _) (hy1 h1) (hz1 h2) ha hb hab
  exact (hsub hx).2 h0

/-- No triangle of a mesh has three vertices on one line. -/
theorem three_on_line {I : Type} {r : I → CTPoint} {R : Set CTPoint} {T : Set (Set I)}
    (hT : ctMesh r R T) (φ : CTPoint →ₗ[ℝ] ℝ)
    (hdet : ∀ a b c : CTPoint, φ a = 0 → φ b = 0 → φ c = 0 → ctDet a b c = 0)
    {S : Set I} (hS : S ∈ T) {i j k : I} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : φ (r i) = 0) (h2 : φ (r j) = 0) (h3 : φ (r k) = 0) : False := by
  obtain ⟨a, b, c, rfl, hd⟩ := hT.2.1 S hS
  have h : φ (r a) = 0 ∧ φ (r b) = 0 ∧ φ (r c) = 0 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj hk
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      rcases hk with rfl | rfl | rfl <;> simp_all
  exact hd (hdet _ _ _ h.1 h.2.1 h.2.2)

/-- Two vertices of one triangle on a side of the hull have no point between them. -/
theorem no_middle {I : Type} {r : I → CTPoint} {R : Set CTPoint} {T : Set (Set I)}
    (hT : ctMesh r R T) (φ ψ : CTPoint →ₗ[ℝ] ℝ) (hφ : ∀ i, 0 ≤ φ (r i))
    (hdet : ∀ a b c : CTPoint, φ a = 0 → φ b = 0 → φ c = 0 → ctDet a b c = 0)
    {S : Set I} (hS : S ∈ T) {v x y : I} (hv : v ∈ S) (hy : y ∈ S)
    (h1 : φ (r v) = 0) (h2 : φ (r x) = 0) (h3 : φ (r y) = 0)
    (h4 : ψ (r v) < ψ (r x)) (h5 : ψ (r x) < ψ (r y))
    (hseg : r x ∈ segment ℝ (r v) (r y)) : False := by
  have hvx : v ≠ x := by rintro rfl; exact lt_irrefl _ h4
  have hxy : x ≠ y := by rintro rfl; exact lt_irrefl _ h5
  have hvy : v ≠ y := by rintro rfl; exact lt_irrefl _ (h4.trans h5)
  obtain ⟨S', hS', hx'⟩ := hT.2.2.1 x
  have m1 : r x ∈ ctArea r S := (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ (Set.mem_image_of_mem r hv))
    (subset_convexHull ℝ _ (Set.mem_image_of_mem r hy)) hseg
  have m2 : r x ∈ ctArea r S' := subset_convexHull ℝ _ ⟨x, hx', rfl⟩
  have m3 : r x ∈ ctArea r (S ∩ S') := by
    rw [← hT.2.2.2.2 S hS S' hS']
    exact ⟨m1, m2⟩
  have m4 := line_face φ (by rintro _ ⟨i, _, rfl⟩; exact hφ i) m3 h2
  have key1 : v ∈ S' := by
    by_contra hcon
    have hsub : convexHull ℝ (r '' (S ∩ S') ∩ {a | φ a = 0}) ⊆ {a | ψ (r x) < ψ a} := by
      apply convexHull_min
      · rintro _ ⟨⟨i, ⟨hiS, hiS'⟩, rfl⟩, hi0⟩
        by_cases hiy : i = y
        · rw [hiy]
          exact h5
        · exact (three_on_line hT φ hdet hS hv hiS hy (fun h => hcon (h ▸ hiS')) hiy hvy
            h1 hi0 h3).elim
      · exact convex_halfSpace_gt ψ.isLinear _
    exact lt_irrefl (ψ (r x)) (hsub m4)
  have key2 : y ∈ S' := by
    by_contra hcon
    have hsub : convexHull ℝ (r '' (S ∩ S') ∩ {a | φ a = 0}) ⊆ {a | ψ a < ψ (r x)} := by
      apply convexHull_min
      · rintro _ ⟨⟨i, ⟨hiS, hiS'⟩, rfl⟩, hi0⟩
        by_cases hiv : i = v
        · rw [hiv]
          exact h4
        · exact (three_on_line hT φ hdet hS hv hiS hy (fun h => hiv h.symm)
            (fun h => hcon (h ▸ hiS')) hvy h1 hi0 h3).elim
      · exact convex_halfSpace_lt ψ.isLinear _
    exact lt_irrefl (ψ (r x)) (hsub m4)
  exact three_on_line hT φ hdet hS' key1 hx' key2 hvx hxy hvy h1 h2 h3

/-- Four points on each leg of a right triangle, with the corner shared. -/
def corner : Fin 7 → CTPoint :=
  ![(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (0, 2), (0, 3)]

/-- Six points on a line and one point outside. -/
def fan : Fin 7 → CTPoint :=
  ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (0, 1)]

theorem det_horizontal (a b c : CTPoint) (ha : LinearMap.snd ℝ ℝ ℝ a = 0)
    (hb : LinearMap.snd ℝ ℝ ℝ b = 0) (hc : LinearMap.snd ℝ ℝ ℝ c = 0) : ctDet a b c = 0 := by
  simp only [LinearMap.snd_apply] at ha hb hc
  simp [ctDet, ha, hb, hc]

theorem det_vertical (a b c : CTPoint) (ha : LinearMap.fst ℝ ℝ ℝ a = 0)
    (hb : LinearMap.fst ℝ ℝ ℝ b = 0) (hc : LinearMap.fst ℝ ℝ ℝ c = 0) : ctDet a b c = 0 := by
  simp only [LinearMap.fst_apply] at ha hb hc
  simp [ctDet, ha, hb, hc]

theorem corner_boundary : ctBoundary corner = Set.univ := by
  ext i
  simp only [Set.mem_univ, iff_true]
  fin_cases i
  · exact ⟨0, -1, by norm_num, fun j => by fin_cases j <;> norm_num [corner]⟩
  · exact ⟨0, -1, by norm_num, fun j => by fin_cases j <;> norm_num [corner]⟩
  · exact ⟨0, -1, by norm_num, fun j => by fin_cases j <;> norm_num [corner]⟩
  · exact ⟨0, -1, by norm_num, fun j => by fin_cases j <;> norm_num [corner]⟩
  · exact ⟨-1, 0, by norm_num, fun j => by fin_cases j <;> norm_num [corner]⟩
  · exact ⟨-1, 0, by norm_num, fun j => by fin_cases j <;> norm_num [corner]⟩
  · exact ⟨-1, 0, by norm_num, fun j => by fin_cases j <;> norm_num [corner]⟩

theorem fan_boundary : ctBoundary fan = Set.univ := by
  ext i
  simp only [Set.mem_univ, iff_true]
  by_cases h : i = 6
  · subst h
    exact ⟨0, 1, by norm_num, fun j => by fin_cases j <;> norm_num [fan]⟩
  · refine ⟨0, -1, by norm_num, fun j => ?_⟩
    fin_cases i <;> first | exact absurd rfl h | (fin_cases j <;> norm_num [fan])

theorem corner_injective : Function.Injective corner := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [corner] at h)

theorem fan_injective : Function.Injective fan := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [fan] at h)

theorem fan_flat (i : Fin 7) (h : i ≠ 6) : LinearMap.snd ℝ ℝ ℝ (fan i) = 0 := by
  fin_cases i <;> first | exact absurd rfl h | norm_num [fan]

theorem corner_no_star {R : Set CTPoint} {T : Set (Set (Fin 7))} (hT : ctMesh corner R T)
    (v : Fin 7) (hv : ∀ S ∈ T, v ∈ S) : False := by
  have hs : ∀ i, 0 ≤ LinearMap.snd ℝ ℝ ℝ (corner i) := fun i => by
    fin_cases i <;> norm_num [corner]
  have hf : ∀ i, 0 ≤ LinearMap.fst ℝ ℝ ℝ (corner i) := fun i => by
    fin_cases i <;> norm_num [corner]
  have half : ∀ a b c : CTPoint, (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c = b → b ∈ segment ℝ a c :=
    fun a b c h => ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, h⟩
  have flat : ∀ x y z : Fin 7, (∃ S ∈ T, x ∈ S ∧ z ∈ S) →
      (corner x).2 = 0 → (corner y).2 = 0 → (corner z).2 = 0 →
      (corner y).1 = (corner x).1 + 1 → (corner z).1 = (corner x).1 + 2 → False := by
    rintro x y z ⟨S, hS, hx, hz⟩ h1 h2 h3 h4 h5
    refine no_middle hT (LinearMap.snd ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) hs det_horizontal hS
      (v := x) (x := y) (y := z) hx hz h1 h2 h3 ?_ ?_ (half _ _ _ ?_)
    · simp only [LinearMap.fst_apply]; linarith
    · simp only [LinearMap.fst_apply]; linarith
    · ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith
  have tall : ∀ x y z : Fin 7, (∃ S ∈ T, x ∈ S ∧ z ∈ S) →
      (corner x).1 = 0 → (corner y).1 = 0 → (corner z).1 = 0 →
      (corner y).2 = (corner x).2 + 1 → (corner z).2 = (corner x).2 + 2 → False := by
    rintro x y z ⟨S, hS, hx, hz⟩ h1 h2 h3 h4 h5
    refine no_middle hT (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ) hf det_vertical hS
      (v := x) (x := y) (y := z) hx hz h1 h2 h3 ?_ ?_ (half _ _ _ ?_)
    · simp only [LinearMap.snd_apply]; linarith
    · simp only [LinearMap.snd_apply]; linarith
    · ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linarith
  have up : ∀ z, ∃ S ∈ T, v ∈ S ∧ z ∈ S := fun z => by
    obtain ⟨S, hS, hz⟩ := hT.2.2.1 z
    exact ⟨S, hS, hv S hS, hz⟩
  have down : ∀ z, ∃ S ∈ T, z ∈ S ∧ v ∈ S := fun z => by
    obtain ⟨S, hS, hz⟩ := hT.2.2.1 z
    exact ⟨S, hS, hz, hv S hS⟩
  clear hv
  fin_cases v
  · exact flat 0 1 2 (up 2) (by norm_num [corner]) (by norm_num [corner])
      (by norm_num [corner]) (by norm_num [corner]) (by norm_num [corner])
  · exact flat 1 2 3 (up 3) (by norm_num [corner]) (by norm_num [corner])
      (by norm_num [corner]) (by norm_num [corner]) (by norm_num [corner])
  · exact flat 0 1 2 (down 0) (by norm_num [corner]) (by norm_num [corner])
      (by norm_num [corner]) (by norm_num [corner]) (by norm_num [corner])
  · exact flat 1 2 3 (down 1) (by norm_num [corner]) (by norm_num [corner])
      (by norm_num [corner]) (by norm_num [corner]) (by norm_num [corner])
  · exact tall 4 5 6 (up 6) (by norm_num [corner]) (by norm_num [corner])
      (by norm_num [corner]) (by norm_num [corner]) (by norm_num [corner])
  · exact tall 0 4 5 (down 0) (by norm_num [corner]) (by norm_num [corner])
      (by norm_num [corner]) (by norm_num [corner]) (by norm_num [corner])
  · exact tall 4 5 6 (down 4) (by norm_num [corner]) (by norm_num [corner])
      (by norm_num [corner]) (by norm_num [corner]) (by norm_num [corner])

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨7, corner, fan, corner_injective, fan_injective, ⟨0, 1, 4, by norm_num [ctDet, corner]⟩,
    ⟨0, 1, 6, by norm_num [ctDet, fan]⟩,
    Or.inl ⟨0, 1, 2, by decide, by decide, by decide, by norm_num [ctDet, corner]⟩,
    by rw [corner_boundary, fan_boundary], ?_⟩
  · rintro ⟨f, T, hP, hQ⟩
    refine corner_no_star hP (f.symm 6) fun S hS => ?_
    obtain ⟨a, b, c, rfl, hd⟩ := hQ.2.1 S hS
    by_contra hcon
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcon
    have off : ∀ i, ¬ f.symm 6 = i → LinearMap.snd ℝ ℝ ℝ (fan (f i)) = 0 := fun i hi =>
      fan_flat _ fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    exact hd (det_horizontal _ _ _ (off a hcon.1) (off b hcon.2.1) (off c hcon.2.2))
