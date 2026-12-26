# CPU test: gba.c is included in the test, which runs small programs.
#   make check
#   make SANITIZER=address,undefined check
CORE_DIR := ../..

CC        ?= cc
CFLAGS    ?= -O2 -g
SANITIZER ?=
ifneq ($(SANITIZER),)
CFLAGS    += -fsanitize=$(SANITIZER) -fno-omit-frame-pointer
LDFLAGS   += -fsanitize=$(SANITIZER)
endif

DEFINES   := -D__LIBRETRO__ -DLOAD_FROM_MEMORY -DHAVE_HLE_BIOS -DINLINE=inline \
	-DHAVE_STDINT_H -DHAVE_INTTYPES_H
INCLUDES  := -I$(CORE_DIR) -I$(CORE_DIR)/src -I$(CORE_DIR)/libretro-common/include
SOURCES   := $(CORE_DIR)/src/sound.c $(CORE_DIR)/src/memory.c \
	$(CORE_DIR)/src/system.c
SOURCES   += $(addprefix $(CORE_DIR)/libretro-common/, memalign.c \
	compat/compat_strl.c compat/compat_posix_string.c compat/compat_strcasestr.c \
	compat/fopen_utf8.c encodings/encoding_utf.c file/file_path.c \
	file/file_path_io.c streams/file_stream.c string/stdstring.c \
	string/rstrtod.c time/rtime.c \
	vfs/vfs_implementation.c)

TARGET := cpu_test

all: $(TARGET)

$(TARGET): cpu_test.c $(CORE_DIR)/src/gba.c $(SOURCES)
	$(CC) $(CFLAGS) $(INCLUDES) $(DEFINES) -o $@ cpu_test.c $(SOURCES) \
		$(LDFLAGS) -lm

check: $(TARGET)
	./$(TARGET)

clean:
	rm -f $(TARGET) $(TARGET).exe

.PHONY: all check clean
