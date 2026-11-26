.PHONY: clean

TARGETS := \
	index.html \
	common \
	lf-current \
	plf-current \
	vfa-current \
	qc-current \
	vc-current \
	slf-current \
	secf-current

clean:
	rm -rf $(TARGETS)
